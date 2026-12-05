"""AIR: operational structure read from the tree-sitter parse tree."""

from __future__ import annotations

import itertools
import random
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from dataclasses import dataclass, field

try:
    import tree_sitter_python
    from tree_sitter import Language, Parser
except ImportError:  # pragma: no cover
    sys.exit("ACL needs tree-sitter: pip install tree-sitter tree-sitter-python")

from .common import short_hash  # noqa: E402

PY_LANGUAGE = Language(tree_sitter_python.language())

# ============================================================================
# 3. AIR - operational intermediate representation (tree-sitter)
# ============================================================================
#
# Everything structural goes through the tree-sitter Python grammar: AIR
# extraction, canonical serialization (raw / normalized hashes) and mutation.
# Mutations are source-preserving rewrites over byte ranges, so formatting and
# comments survive; Python's own compiler is used only to *run* programs.

PUSH_METHODS = {"append", "appendleft", "add"}
POP_METHODS = {"pop", "popleft", "remove", "discard"}
HEAP_PUSH = {"heappush"}
HEAP_POP = {"heappop", "heapreplace", "heappushpop"}
MIRROR = {"<": ">", ">": "<", "<=": ">=", ">=": "<="}
PATTERN_TYPES = {
    "pattern_list",
    "tuple_pattern",
    "list_pattern",
    "tuple",
    "list",
    "parenthesized_expression",
    "list_splat_pattern",
}


def _make_parser() -> Parser:
    try:
        return Parser(PY_LANGUAGE)  # py-tree-sitter >= 0.22
    except TypeError:  # older bindings
        parser = Parser()
        parser.set_language(PY_LANGUAGE)
        return parser


PARSER = _make_parser()


def ts_parse(src: str, strict: bool = True):
    tree = PARSER.parse(src.encode())
    if strict and tree.root_node.has_error:
        raise SyntaxError("tree-sitter reported a parse error:\n" + src)
    return tree


def ts_text(node) -> str:
    return node.text.decode()


def ts_function(tree):
    fns = [c for c in tree.root_node.named_children if c.type == "function_definition"]
    if len(fns) != 1:
        raise ValueError(f"expected one function definition, found {len(fns)}")
    return fns[0]


def ts_walk(node):
    """Pre-order traversal (iterative)."""
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(reversed(n.children))


def same_node(a, b) -> bool:
    return (
        a is not None
        and b is not None
        and a.type == b.type
        and a.start_byte == b.start_byte
        and a.end_byte == b.end_byte
    )


def is_field(node, field: str) -> bool:
    return node.parent is not None and same_node(node.parent.child_by_field_name(field), node)


def is_variable(node) -> bool:
    """An identifier that names a variable (not `obj.attr` or `f(name=...)`)."""
    if node.type != "identifier" or node.parent is None:
        return False
    p = node.parent
    if p.type == "attribute" and is_field(node, "attribute"):
        return False
    if p.type == "keyword_argument" and is_field(node, "name"):
        return False
    if p.type == "function_definition" and is_field(node, "name"):
        return False
    return True


def identifiers_in(node) -> set[str]:
    return {ts_text(n) for n in ts_walk(node) if is_variable(n)}


def target_identifiers(node):
    """Names bound by an assignment target; `a[i] = ...` and `o.x = ...` bind none."""
    if node is None:
        return
    if node.type == "identifier":
        yield ts_text(node)
    elif node.type in PATTERN_TYPES:
        for c in node.named_children:
            yield from target_identifiers(c)


def param_names(fn) -> list[str]:
    names = []
    for p in fn.child_by_field_name("parameters").named_children:
        if p.type == "identifier":
            names.append(ts_text(p))
        else:
            name = p.child_by_field_name("name")
            ident = (
                name
                if name is not None
                else next((c for c in p.named_children if c.type == "identifier"), None)
            )
            if ident is not None:
                names.append(ts_text(ident))
    return names


ANNOTATION_PREFIXES = {"typing", "collections", "abc", "Optional", "Union"}
LIST_ANNOTATIONS = ("list", "List", "tuple", "Tuple", "Sequence", "MutableSequence")
HASH_ANNOTATIONS = (
    "dict",
    "Dict",
    "DefaultDict",
    "set",
    "frozenset",
    "FrozenSet",
    "Mapping",
    "MutableMapping",
    "Set",
    "AbstractSet",
    "MutableSet",
    "Counter",
    "defaultdict",
    "OrderedDict",
    "ChainMap",
)


def _annotation_kind(text: str) -> str | None:
    """ "hash" / "list" when every alternative of the annotation agrees.

    Qualifiers are skipped (typing.Mapping, Optional[dict]); each alternative of
    `Union[a, b]` or `a | b` is classified by its outermost name, so a mixed
    union such as `list | dict` claims no kind.
    """
    body = text.strip()
    union = re.fullmatch(r"(?:typing\.)?Union\[(.*)\]", body, re.S)
    alternatives = _split_top(union.group(1), ",") if union else _split_top(body, "|")
    kinds = set()
    for alt in alternatives:
        ids = re.findall(r"[A-Za-z_][A-Za-z_0-9]*", alt)
        head = next((w for w in ids if w not in ANNOTATION_PREFIXES), "")
        if head == "None":
            continue
        kinds.add(
            "hash" if head in HASH_ANNOTATIONS else "list" if head in LIST_ANNOTATIONS else None
        )
    return kinds.pop() if len(kinds) == 1 else None


def _split_top(text: str, sep: str) -> list[str]:
    """Split on *sep* outside brackets: `Dict[str, int], set` -> two parts."""
    parts, depth, cur = [], 0, []
    for ch in text:
        depth += ch in "[("
        depth -= ch in "])"
        if ch == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


def annotated_kinds(fn) -> dict[str, str]:
    """Container kind of parameters from their annotation or default value:
    `table: dict` is a hash even when subscripted, `items: list` is a list even
    when it is never indexed."""
    found = {}
    for p in fn.child_by_field_name("parameters").named_children:
        name = p.child_by_field_name("name")
        if name is None:
            name = next((c for c in p.named_children if c.type == "identifier"), None)
        if name is None:
            continue
        ann = p.child_by_field_name("type")
        default = p.child_by_field_name("value")
        kind = _annotation_kind(ts_text(ann)) if ann else None
        if kind is None:
            kind = AIRExtractor._kind_of(default)
        if kind in ("hash", "list"):
            found[ts_text(name)] = kind
    return found


def _int_literal(xs) -> int | None:
    """Value of a literal integer bound, signs folded: `-0x3` -> -3, `--3` -> 3."""
    if len(xs) != 1:
        return None
    n, sign = xs[0], 1
    while n.type == "unary_operator":
        op = n.child_by_field_name("operator")
        if op is None or ts_text(op) not in "+-":
            return None
        sign = -sign if ts_text(op) == "-" else sign
        n = n.child_by_field_name("argument")
    if n is None or n.type != "integer":
        return None
    try:
        return sign * int(ts_text(n).replace("_", ""), 0)
    except ValueError:
        return None


def _slice_bounded(start: int | None, stop: int | None, step: int) -> bool:
    """Whether literal slice bounds cap its length (None = omitted)."""
    if step < 0:  # walking down: a nonnegative start, or a negative stop
        return (start is not None and start >= 0) or (
            stop is not None and stop < 0 and (start is None or start < 0)
        )
    return (start is not None and start < 0) or (
        stop is not None and stop >= 0 and (start is None or start >= 0)
    )


def slice_is_constant(node) -> bool:
    """`a[:8]`, `a[2:5]`, `a[-3:]`, `a[8::-1]`: at most a literal number of elements.

    With a positive step the slice is bounded by a negative start (`a[-3:8]`)
    or a nonnegative stop after an omitted/nonnegative start (`a[2:5]`). With a
    negative step the roles swap: a nonnegative start (`a[8::-1]`) or a
    negative stop after an omitted/negative start (`a[-1:-4:-1]`). An unknown
    step bounds nothing.
    """
    parts = [[]]
    for c in node.children:
        if c.type == ":":
            parts.append([])
        else:
            parts[-1].append(c)
    if len(parts) < 2:
        return False

    def literal(xs) -> int | None:
        return _int_literal(xs)

    start, stop = parts[0], parts[1]
    step = parts[2] if len(parts) > 2 else []
    k = literal(step) if step else 1
    if k is None or k == 0:
        return False
    j = literal(start) if start else None
    e = literal(stop) if stop else None
    if (start and j is None) or (stop and e is None):
        return False  # a non-literal bound: only literal slices are known small
    return _slice_bounded(j, e, k)


def _range_attribute(header) -> str | None:
    """`range(cfg.limit)` / `range(0, cfg.limit)` -> "cfg.limit", else None."""
    if header is None or header.type != "call":
        return None
    func = header.child_by_field_name("function")
    if func is None or ts_text(func) != "range":
        return None
    args = positional_args(header)
    if not args or args[-1 if len(args) < 3 else 1].type != "attribute":
        return None
    return ts_text(args[-1 if len(args) < 3 else 1])


def _loop_transfers(node) -> set[str]:
    """ "break" / "continue" statements in *node* that leave its enclosing loop
    (not ones inside a nested loop or function)."""
    found: set[str] = set()
    stack = [node]
    while stack:
        n = stack.pop()
        if n.type in ("break_statement", "continue_statement"):
            found.add(n.type.split("_")[0])
            continue
        if n.type in ("for_statement", "while_statement") or n.type in DEF_TYPES:
            continue
        stack.extend(n.named_children)
    return found


def function_locals(fn) -> list[str]:
    names = param_names(fn)
    binders = {
        "assignment": "left",
        "augmented_assignment": "left",
        "for_statement": "left",
        "for_in_clause": "left",
        "named_expression": "name",
    }
    for n in ts_walk(fn):
        field_name = binders.get(n.type)
        if field_name:
            for name in target_identifiers(n.child_by_field_name(field_name)):
                if name not in names:
                    names.append(name)
    return names


def comparison_parts(node):
    """(left, op, right) for a single binary comparison with an ordering op."""
    if node.type != "comparison_operator" or len(node.children) != 3:
        return None
    left, op, right = node.children
    return (left, op.type, right) if op.type in MIRROR else None


# ---- AIR ---------------------------------------------------------------------

DEF_TYPES = {"function_definition", "class_definition", "lambda", "decorated_definition"}
COMPREHENSIONS = {
    "list_comprehension",
    "set_comprehension",
    "dictionary_comprehension",
    "generator_expression",
}
SELF_NAMES = {"self", "cls"}
LINEAR_BUILTINS = {"sum", "max", "min", "sorted", "any", "all", "list", "set", "tuple", "frozenset"}
SEQUENCE_METHODS = {
    "append",
    "pop",
    "insert",
    "index",
    "count",
    "extend",
    "sort",
    "popleft",
    "appendleft",
}
AGGREGATE_RE = re.compile(r"(sum|max|min|any|all)\s*\(")
HASH_CTORS = {"set", "dict", "frozenset", "Counter", "defaultdict", "OrderedDict"}


@dataclass
class LoopInfo:
    index: int
    kind: str
    depth: int
    parent: LoopInfo | None
    header: str
    extent: str
    node: object
    var: str = ""
    line: int = 0
    amortized: bool = False
    reason: str = ""

    def chain(self):
        loop = self
        while loop is not None:
            yield loop
            loop = loop.parent


@dataclass
class AIR:
    function: str
    line: int
    params: list
    loops: list
    states: list
    containers: dict
    heap: bool
    naive_bound: str
    bound: str
    evidence: list = field(default_factory=list)
    hidden: list = field(default_factory=list)
    hints: list = field(default_factory=list)
    uncertainties: list = field(default_factory=list)


def format_bound(factors: list[str], log: bool) -> str:
    if not factors:
        return "O(log n)" if log else "O(1)"
    counts = Counter(factors)
    parts = []
    for name in sorted(counts, key=lambda s: (s != "n", s)):
        parts.append(name if counts[name] == 1 else f"{name}^{counts[name]}")
    return "O(" + "*".join(parts) + (" log n" if log else "") + ")"


def call_target(call):
    """For `c.method(...)` -> (c, method); for `heapq.f(c, ...)` -> (c, f)."""
    func = call.child_by_field_name("function")
    if func is None or func.type != "attribute":
        return None
    obj = func.child_by_field_name("object")
    attr = ts_text(func.child_by_field_name("attribute"))
    if obj.type != "identifier":
        return None
    if ts_text(obj) == "heapq":
        args = call.child_by_field_name("arguments").named_children
        if args and args[0].type == "identifier" and attr in HEAP_PUSH | HEAP_POP:
            return ts_text(args[0]), attr
        return None
    return ts_text(obj), attr


def positional_args(call) -> list:
    args = call.child_by_field_name("arguments")
    if args is None:
        return []
    if args.type == "generator_expression":  # f(x for x in a)
        return [args]
    return [a for a in args.named_children if a.type not in ("keyword_argument", "comment")]


def own_walk(node):
    """Pre-order traversal that does not enter nested defs, classes or lambdas."""
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(reversed([c for c in n.children if c.type not in DEF_TYPES]))


def line_of(node) -> int:
    return node.start_point[0] + 1


class AIRExtractor:
    """AIR for one function (or the top-level code of a module) from its
    tree-sitter node: loop nest with extents (comprehensions included), state
    variables, container push/pop sites, the amortization rule, hidden linear
    work inside loops, and pattern-based optimization hints. Nested functions,
    classes and lambdas are not entered; they are analyzed on their own."""

    def __init__(self, node, name: str | None = None):
        self.root = node
        if node.type == "function_definition":
            self.body = node.child_by_field_name("body")
            self.params = param_names(node)
            self.name = name or ts_text(node.child_by_field_name("name"))
            self.short_name = ts_text(node.child_by_field_name("name"))
        else:
            self.body, self.params = node, []
            self.name = self.short_name = name or "<module>"
        self.size_params = [p for p in self.params if p not in SELF_NAMES]
        self.seq_params = self._sequence_params()
        self.kinds = self._variable_kinds()
        self.loops: list[LoopInfo] = []
        self.stack: list[LoopInfo] = []
        self.ops: list[tuple[str, str, tuple]] = []
        self.states: set[str] = set()
        self.hidden: list[dict] = []
        self.heap = False
        self.heap_in_loop = False
        self.has_try = False
        self.recursive = False

    # -- pre-passes -----------------------------------------------------------
    def _walk(self):
        for child in self.body.children:
            if child.type not in DEF_TYPES:
                yield from own_walk(child)

    def _sequence_params(self) -> set[str]:
        """Parameters used as sequences: len(p), enumerate(p), p[...], `for x in p`."""
        seq = set()
        for n in self._walk():
            if n.type == "call":
                func = n.child_by_field_name("function")
                args = positional_args(n)
                if (
                    func.type == "identifier"
                    and ts_text(func) in ("len", "enumerate")
                    and args
                    and args[0].type == "identifier"
                ):
                    seq.add(ts_text(args[0]))
            elif n.type == "subscript":
                value = n.child_by_field_name("value")
                if value.type == "identifier":
                    seq.add(ts_text(value))
            elif n.type in ("for_statement", "for_in_clause"):
                right = n.child_by_field_name("right")
                if right is not None and right.type == "identifier":
                    seq.add(ts_text(right))
            elif n.type == "attribute" and n.parent is not None and n.parent.type == "call":
                obj = n.child_by_field_name("object")
                if (
                    obj.type == "identifier"
                    and ts_text(n.child_by_field_name("attribute")) in SEQUENCE_METHODS
                ):
                    seq.add(ts_text(obj))
        return seq & set(self.size_params)

    @staticmethod
    def _kind_of(expr) -> str | None:
        if expr is None:
            return None
        t = expr.type
        if t in ("list", "list_comprehension"):
            return "list"
        if t in ("set", "set_comprehension", "dictionary", "dictionary_comprehension"):
            return "hash"
        if t == "binary_operator" and expr.child_by_field_name("left").type == "list":
            return "list"
        if t == "call":
            func = expr.child_by_field_name("function")
            name = (
                ts_text(func)
                if func.type == "identifier"
                else (
                    ts_text(func.child_by_field_name("attribute"))
                    if func.type == "attribute"
                    else ""
                )
            )
            if name in ("list", "sorted"):
                return "list"
            if name in HASH_CTORS:
                return "hash"
            if name == "deque":
                return "deque"
        return None

    def _variable_kinds(self) -> dict[str, str]:
        """Flow-insensitive container kind per local: list, hash, deque or mixed."""
        kinds: dict[str, str] = {p: "list" for p in self.seq_params}
        if self.root.type == "function_definition":
            kinds.update(annotated_kinds(self.root))
        for n in self._walk():
            if n.type != "assignment":
                continue
            left = n.child_by_field_name("left")
            kind = self._kind_of(n.child_by_field_name("right"))
            if left is None or left.type != "identifier":
                continue
            name = ts_text(left)
            if name in kinds and kinds[name] != kind:
                kinds[name] = "mixed"
            else:
                kinds[name] = kind
        return {k: v for k, v in kinds.items() if v}

    def _extent(self, header) -> str:
        # a name used only as `obj.attr` (a flag, a config) is not a size
        objects = {
            ts_text(n) for n in own_walk(header) if n.type == "identifier" and is_field(n, "object")
        }
        plain = {
            ts_text(n) for n in own_walk(header) if is_variable(n) and not is_field(n, "object")
        }
        names = identifiers_in(header) - (objects - plain)
        if names & self.seq_params:
            return "n"
        others = sorted(names & (set(self.size_params) - self.seq_params))
        if others:
            return others[0]
        # range(cfg.limit): the field is the size, not a flag
        sized = _range_attribute(header)
        return sized if sized is not None else "n"

    # -- traversal ----------------------------------------------------------
    def visit(self, node):
        t = node.type
        if t in DEF_TYPES:
            return
        if t == "for_statement":
            self._loop(
                node,
                "for",
                node.child_by_field_name("right"),
                [node.child_by_field_name("body")],
                node.child_by_field_name("alternative"),
                ts_text(node.child_by_field_name("left")),
            )
            return
        if t == "while_statement":
            self._loop(
                node,
                "while",
                node.child_by_field_name("condition"),
                [node.child_by_field_name("body")],
                node.child_by_field_name("alternative"),
            )
            return
        if t in COMPREHENSIONS:
            self._comprehension(node)
            return
        if t == "try_statement":
            self.has_try = True
        elif t in ("assignment", "augmented_assignment"):
            self.states.update(target_identifiers(node.child_by_field_name("left")))
        elif t == "call":
            self._record_call(node)
        elif t == "comparison_operator":
            self._membership(node)
        elif t == "subscript":
            sub = node.child_by_field_name("subscript")
            if sub is not None and sub.type == "slice" and not slice_is_constant(sub):
                self._hidden(node, "slice copies its elements")
        for child in node.named_children:
            self.visit(child)

    def _new_loop(self, node, kind, header, var="") -> LoopInfo:
        info = LoopInfo(
            len(self.loops),
            kind,
            len(self.stack),
            self.stack[-1] if self.stack else None,
            ts_text(header),
            self._extent(header),
            node,
            var,
            line_of(node),
        )
        self.loops.append(info)
        return info

    def _loop(self, node, kind, header, bodies, alternative, var=""):
        info = self._new_loop(node, kind, header, var)
        self.visit(header)
        self.stack.append(info)
        for body in bodies:
            if body is not None:
                self.visit(body)
        self.stack.pop()
        if alternative is not None:
            self.visit(alternative)

    def _comprehension(self, node):
        """Each `for` clause is a loop nested in the previous one; the element
        expression and `if` clauses run in the innermost one."""
        pushed = 0
        for clause in node.named_children:
            if clause.type != "for_in_clause":
                continue
            header = clause.child_by_field_name("right")
            info = self._new_loop(
                clause, "comprehension", header, ts_text(clause.child_by_field_name("left"))
            )
            self.visit(header)
            self.stack.append(info)
            pushed += 1
        for child in node.named_children:
            if child.type != "for_in_clause":
                self.visit(child)
        for _ in range(pushed):
            self.stack.pop()

    def _exits_after(self, node) -> str:
        """How often `node` runs per iteration of the innermost loop.

        "once": the function then returns or raises before the loop iterates
        again; "entry": the loop then breaks, so the work runs once per entry;
        "repeat": otherwise. A later statement that may `continue` the loop
        means "repeat"; one that may `break` it weakens "once" to "entry"; a
        raise inside a `try` with handlers below the loop is caught, not an exit.
        """
        stop = self.stack[-1].node
        weakest = "once"
        while node is not None and not same_node(node, stop):
            if node.type in COMPREHENSIONS:
                return "repeat"  # the comprehension is the loop
            parent = node.parent
            if parent is not None and parent.type == "block":
                verdict, weakest = self._after_in_block(node, parent, stop, weakest)
                if verdict:
                    return verdict
            if parent is not None and parent.type in ("for_statement", "while_statement"):
                return "repeat"  # reached a loop body/header boundary
            node = parent
        return "repeat"

    def _after_in_block(self, node, block, stop, weakest) -> tuple[str | None, str]:
        """Scan `node` and its later siblings in *block*: (verdict or None, weakest)."""
        siblings = block.named_children
        idx = next(i for i, c in enumerate(siblings) if same_node(c, node))
        for pos, later in enumerate(itertools.islice(siblings, idx, None)):
            t = later.type
            if t == "return_statement" or (
                t == "raise_statement" and not self._caught(block, stop)
            ):
                return weakest, weakest
            if t in ("raise_statement", "continue_statement"):
                return "repeat", weakest
            if t == "break_statement":
                return "entry", weakest
            if pos == 0:
                continue  # holds `node`: its other branches are not on this path
            transfers = _loop_transfers(later)
            if "continue" in transfers:
                return "repeat", weakest
            if "break" in transfers:
                weakest = "entry"
        return None, weakest

    @staticmethod
    def _caught(block, stop) -> bool:
        """Whether a raise in *block* lands in a handler below loop *stop*."""
        node = block
        while node is not None and not same_node(node, stop):
            parent = node.parent
            if (
                parent is not None
                and parent.type == "try_statement"
                and same_node(parent.child_by_field_name("body"), node)
                and any(c.type == "except_clause" for c in parent.named_children)
            ):
                return True
            node = parent
        return False

    def _hidden(self, node, why: str):
        if not self.stack:
            return
        runs = self._exits_after(node)
        loops = self.stack if runs == "repeat" else self.stack[:-1] if runs == "entry" else []
        if loops:
            self.hidden.append(
                dict(
                    line=line_of(node),
                    code=ts_text(node)[:60],
                    why=why,
                    loops=tuple(l.index for l in loops),
                )
            )

    def _record_call(self, call):
        func = call.child_by_field_name("function")
        args = positional_args(call)
        if func.type == "identifier":
            name = ts_text(func)
            if self.root.type == "function_definition" and name == self.short_name:
                self.recursive = True
            if name in LINEAR_BUILTINS and len(args) == 1 and args[0].type not in COMPREHENSIONS:
                self._hidden(call, f"{name}() walks its whole argument")
        elif func.type == "attribute":
            attr = ts_text(func.child_by_field_name("attribute"))
            obj = func.child_by_field_name("object")
            kind = self.kinds.get(ts_text(obj)) if obj.type == "identifier" else None
            if kind != "hash":
                if attr in ("index", "count", "remove"):
                    self._hidden(call, f".{attr}() scans the sequence")
                elif attr == "insert":
                    self._hidden(call, ".insert() shifts every later element")
                elif attr == "pop" and args and ts_text(args[0]) != "-1":
                    self._hidden(call, ".pop(i) shifts every later element")
            if attr == "copy":
                self._hidden(call, ".copy() copies the container")
        target = call_target(call)
        if target is None:
            return
        container, method = target
        loops = tuple(l.index for l in self.stack)
        if method in HEAP_PUSH | HEAP_POP:
            self.heap = True
            self.heap_in_loop |= bool(self.stack)
            self.ops.append((container, "push" if method in HEAP_PUSH else "pop", loops))
        elif method in PUSH_METHODS:
            self.ops.append((container, "push", loops))
        elif method in POP_METHODS:
            self.ops.append((container, "pop", loops))

    def _membership(self, node):
        ops = [c.type for c in node.children if not c.is_named]
        if not ({"in", "not in"} & set(ops)):
            return
        right = node.children[-1]
        if right.type == "list_comprehension" or (
            right.type == "identifier" and self.kinds.get(ts_text(right)) == "list"
        ):
            self._hidden(node, "membership test on a list scans it")

    # -- analysis -----------------------------------------------------------
    @staticmethod
    def _direct_pops(loop: LoopInfo) -> set[str]:
        """Containers popped by a top-level statement of the loop body, i.e. on
        every iteration (not under an if)."""
        popped = set()
        pop_methods = POP_METHODS | HEAP_POP
        for stmt in loop.node.child_by_field_name("body").named_children:
            if stmt.type != "expression_statement" or not stmt.named_children:
                continue
            expr = stmt.named_children[0]
            if expr.type == "assignment":
                expr = expr.child_by_field_name("right")
            if expr is None or expr.type != "call":
                continue
            target = call_target(expr)
            if target and target[1] in pop_methods:
                popped.add(target[0])
        return popped

    def _amortize(self):
        """A while-loop whose condition reads container C, which pops C on every
        iteration, and whose C-pushes all sit outside it (in an enclosing loop or
        before it) runs at most (#pushes) times over the whole execution, so it
        adds no multiplicative factor to the bound."""
        pushes_by_name: dict[str, list[frozenset]] = {}
        for name, op, loops in self.ops:
            if op == "push":
                pushes_by_name.setdefault(name, []).append(frozenset(loops))
        for w in self.loops:
            if w.kind != "while" or w.parent is None:
                continue
            reads = identifiers_in(w.node.child_by_field_name("condition"))
            ancestors = {l.index for l in w.parent.chain()}
            for c in sorted(reads & self._direct_pops(w)):
                pushes = pushes_by_name.get(c)
                if pushes and all(w.index not in loops and loops <= ancestors for loops in pushes):
                    w.amortized = True
                    w.reason = (
                        f"line {w.line}: while over `{c}` pops `{c}` every "
                        f"iteration and `{c}` is pushed only outside it, so "
                        f"total iterations <= total pushes"
                    )
                    break

    def _hints(self) -> list[str]:
        hints = []
        for inner in self.loops:
            outer = inner.parent
            if inner.kind != "for" or outer is None or outer.kind != "for" or not outer.var:
                continue
            header = inner.node.child_by_field_name("right")
            if not (
                header.type == "call" and ts_text(header.child_by_field_name("function")) == "range"
            ):
                continue
            first = positional_args(header)[:1]
            outer_vars = {v.strip() for v in outer.var.split(",")}
            if (
                not first
                or not (identifiers_in(first[0]) & outer_vars)
                or len(positional_args(header)) < 2
            ):
                continue
            body = ts_text(inner.node.child_by_field_name("body"))
            if "==" in body and "+" in body:
                what = (
                    "pair-sum test: a dict of complements finds it in one pass "
                    "(mind pair order and floats, see two_sum_guarded)"
                )
            elif "==" in body:
                what = (
                    "pairwise equality: a set/dict finds it in one pass (mind "
                    "hashability and NaN, see dup_guarded)"
                )
            else:
                what = (
                    "pairwise scan: consider sorting + two pointers, hashing, "
                    "or a monotonic stack/deque"
                )
            hints.append(f"line {outer.line}: pairwise loops over i < j -> {what}")
        for w in self.loops:
            if w.kind != "while" or w.amortized:
                continue
            cond = w.node.child_by_field_name("condition")
            if not any(n.type == "subscript" for n in own_walk(cond)):
                continue
            decremented = {
                ts_text(n.child_by_field_name("left"))
                for n in own_walk(w.node.child_by_field_name("body"))
                if n.type == "augmented_assignment"
                and ts_text(n.child_by_field_name("operator")) == "-="
            }
            if decremented & identifiers_in(cond):
                hints.append(
                    f"line {w.line}: backward scan for the nearest "
                    f"smaller/greater element -> a monotonic stack makes "
                    f"it O(n) overall"
                )
        seen_fixes: set = set()
        aggregates = [h for h in self.hidden if AGGREGATE_RE.match(h["code"])]
        for h in self.hidden:
            if "slice" in h["why"] and any(
                a["line"] == h["line"] and h["code"] in a["code"] for a in aggregates
            ):
                continue  # max(a[i:j]): one hint covers both
            if "membership" in h["why"]:
                fix = "keep a set alongside (or instead of) the list"
            elif "shifts" in h["why"]:
                fix = "use collections.deque (popleft/appendleft)"
            elif AGGREGATE_RE.match(h["code"]):
                fix = (
                    "maintain the aggregate incrementally (running total, prefix "
                    "sums, or a monotonic deque for max/min)"
                )
            elif "slice" in h["why"] or "walks" in h["why"]:
                fix = (
                    "hoist the copy out of the loop if its input does not change, "
                    "or iterate over the original (indices, itertools.islice) "
                    "instead of copying"
                )
            elif "scans" in h["why"]:
                fix = "keep a dict of positions/counts"
            else:
                fix = "avoid repeating it inside the loop"
            key = (h["line"], fix)
            if key not in seen_fixes:
                seen_fixes.add(key)
                hints.append(f"line {h['line']}: `{h['code']}` inside a loop -> {fix}")
        return list(dict.fromkeys(hints))

    def run(self) -> AIR:
        if self.root.type == "function_definition":
            self.visit(self.body)
        else:
            for child in self.body.named_children:
                self.visit(child)
        self._amortize()
        naive = max(([l.extent for l in loop.chain()] for loop in self.loops), key=len, default=[])
        chains = [[l.extent for l in loop.chain() if not l.amortized] for loop in self.loops]
        chains += [
            [self.loops[i].extent for i in h["loops"] if not self.loops[i].amortized] + ["n"]
            for h in self.hidden
        ]
        real = max(chains, key=len, default=[])
        containers = defaultdict(Counter)
        for name, op, _ in self.ops:
            containers[name][op] += 1
        uncertain = []
        if self.has_try:
            uncertain.append("try/except fallback path included in the bound")
        if self.heap:
            uncertain.append("heap operations cost O(log n) each")
        if any(l.extent != "n" for l in self.loops):
            uncertain.append("some loop extents are bounded by a non-sequence parameter")
        if any(l.kind == "while" and not l.amortized for l in self.loops):
            uncertain.append("while-loop trip counts are assumed to be ~n")
        if self.recursive:
            uncertain.append("recursive: the bound ignores the recursion")
        return AIR(
            function=self.name,
            line=line_of(self.root),
            params=self.params,
            loops=[
                dict(
                    kind=l.kind,
                    line=l.line,
                    depth=l.depth,
                    header=l.header,
                    extent=l.extent,
                    amortized=l.amortized,
                )
                for l in self.loops
            ],
            states=sorted(self.states),
            containers={k: dict(v) for k, v in containers.items()},
            heap=self.heap,
            naive_bound=format_bound(naive, False),
            bound=format_bound(real, self.heap_in_loop),
            evidence=[l.reason for l in self.loops if l.amortized],
            hidden=[{k: v for k, v in h.items() if k != "loops"} for h in self.hidden],
            hints=self._hints(),
            uncertainties=uncertain,
        )


def extract_air(src: str) -> AIR:
    return AIRExtractor(ts_function(ts_parse(src))).run()


# ---- canonical serialization (for convergence counting) ----------------------


def serialize(node, rename: dict | None = None, orient: bool = False) -> str:
    """S-expression of the tree without whitespace or comments. With `rename`,
    variables (and the function name, under key None) are renamed; with
    `orient`, `x > y` is written as `y < x` and `x >= y` as `y <= x`."""
    rename = rename or {}
    if node.type == "comment":
        return ""
    if node.type == "identifier":
        name = ts_text(node)
        if (
            node.parent is not None
            and node.parent.type == "function_definition"
            and is_field(node, "name")
        ):
            return rename.get(None, name)
        return rename.get(name, name) if is_variable(node) else name
    if node.child_count == 0:
        return f"{node.type}:{ts_text(node)}" if node.is_named else node.type
    parts = comparison_parts(node) if orient else None
    if parts and parts[1] in (">", ">="):
        left, op, right = parts
        body = [serialize(right, rename, orient), MIRROR[op], serialize(left, rename, orient)]
    else:
        body = [serialize(c, rename, orient) for c in node.children]
    return "(" + node.type + " " + " ".join(b for b in body if b) + ")"


def oriented_order(node, local: set[str]) -> list[str]:
    """Locals in order of first appearance, reading comparisons in canonical
    orientation so that flipped variants produce the same order."""
    order: list[str] = []

    def visit(n):
        if n.type == "identifier" and is_variable(n) and ts_text(n) in local:
            if ts_text(n) not in order:
                order.append(ts_text(n))
            return
        parts = comparison_parts(n)
        children = [parts[2], parts[0]] if parts and parts[1] in (">", ">=") else n.children
        for c in children:
            visit(c)

    visit(node)
    return order


def raw_hash(src: str) -> str:
    return short_hash(serialize(ts_parse(src).root_node))


def normalized_hash(src: str) -> str:
    tree = ts_parse(src)
    fn = ts_function(tree)
    order = oriented_order(fn, set(function_locals(fn)))
    mapping: dict = {name: f"v{i}" for i, name in enumerate(order)}
    mapping[None] = "f"
    return short_hash(serialize(tree.root_node, mapping, orient=True))


# ---- source-preserving rewriting and mutation --------------------------------


def render(src: bytes, node, rename: dict, flip: Callable[[object], bool]) -> str:
    """Re-emit the source of `node`, keeping every byte between children as is
    (whitespace, comments), renaming identifiers and flipping chosen comparisons."""
    out: list[str] = []
    _render_into(src, node, rename, flip, out)
    return "".join(out)


def _render_into(src: bytes, node, rename: dict, flip: Callable[[object], bool], out: list) -> None:
    """Append the rendering of `node` to `out`. One shared list, so every byte
    is copied once instead of once per tree level."""
    if node.type == "identifier":
        name = ts_text(node)
        if (
            node.parent is not None
            and node.parent.type == "function_definition"
            and is_field(node, "name")
        ):
            out.append(rename.get(None, name))
        else:
            out.append(rename.get(name, name) if is_variable(node) else name)
        return
    if node.child_count == 0:
        out.append(src[node.start_byte : node.end_byte].decode())
        return
    parts = comparison_parts(node)
    if parts and flip(node):
        left, op, right = parts
        # right is rendered before left: keeps the order flip() is consulted in
        _render_into(src, right, rename, flip, out)
        out.append(f" {MIRROR[op]} ")
        _render_into(src, left, rename, flip, out)
        return
    cursor = node.start_byte
    for child in node.children:
        start = child.start_byte
        if start > cursor:  # most neighbours touch: nothing to decode between them
            out.append(src[cursor:start].decode())
        _render_into(src, child, rename, flip, out)
        cursor = child.end_byte
    if node.end_byte > cursor:
        out.append(src[cursor : node.end_byte].decode())


WORDS = [
    "alpha",
    "beta",
    "gamma",
    "delta",
    "omega",
    "tmp",
    "val",
    "idx",
    "acc",
    "buf",
    "cur",
    "pos",
    "mark",
    "node",
    "item",
    "slot",
    "lo",
    "hi",
]


def mutate(src: str, rng: random.Random) -> str:
    """Consistent alpha-renaming of locals (and the function) plus random
    `x < y` <-> `y > x` flips. Sound for side-effect-free comparison operands."""
    tree = ts_parse(src)
    fn = ts_function(tree)
    used: set[str] = set()
    mapping: dict = {}
    for name in function_locals(fn):
        while True:
            new = f"{rng.choice(WORDS)}_{rng.randrange(1000)}"
            if new not in used:
                used.add(new)
                mapping[name] = new
                break
    mapping[None] = f"fn_{rng.randrange(10**6)}"
    out = render(src.encode(), tree.root_node, mapping, lambda _n: rng.random() < 0.5)
    ts_parse(out)  # the rewrite must still parse cleanly
    return out
