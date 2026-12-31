"""AIR: operational structure read from the tree-sitter parse tree."""

from __future__ import annotations

import functools
import itertools
import random
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

try:
    import tree_sitter_python
    from tree_sitter import Language, Parser
except ImportError:  # pragma: no cover
    sys.exit("quadfix needs tree-sitter: pip install tree-sitter tree-sitter-python")

from .common import factor_degree, short_hash  # noqa: E402
from .mechanisms import pattern_confidence  # noqa: E402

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
FILL_METHODS = PUSH_METHODS | {"extend", "insert", "update", "setdefault"}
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


def _variable_under(node, parent) -> bool:
    """is_variable with the parent handed in by the caller: Node.parent costs
    O(depth) in py-tree-sitter, so a walk that classifies every node makes deep
    expressions quadratic if it looks the parent up per node."""
    if node.type != "identifier" or parent is None:
        return False
    if parent.type == "attribute" and same_node(parent.child_by_field_name("attribute"), node):
        return False
    if parent.type == "keyword_argument" and same_node(parent.child_by_field_name("name"), node):
        return False
    if parent.type == "function_definition" and same_node(parent.child_by_field_name("name"), node):
        return False
    return True


def is_variable(node) -> bool:
    """An identifier that names a variable (not `obj.attr` or `f(name=...)`)."""
    return _variable_under(node, node.parent)


BINDERS = {"assignment": "left", "for_statement": "left", "for_in_clause": "left"}


def _store_under(node, parent) -> bool:
    """is_store with the immediate parent handed in by the caller."""
    top = node
    while parent is not None and parent.type in PATTERN_TYPES:
        top = parent
        parent = parent.parent
    if parent is None:
        return False
    field = BINDERS.get(parent.type)
    if parent.type == "named_expression":
        field = "name"
    return field is not None and same_node(parent.child_by_field_name(field), top)


def is_store(node) -> bool:
    """`x` in `x = ...`, `for x in`, `(a, b) = ...`: a plain binding, not a read."""
    return _store_under(node, node.parent)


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
    # quadfix false positive: reports O(n^2) for the nested loops, but each alternative is a
    # disjoint piece of the annotation text, so the identifiers scanned in total are linear in its
    # length.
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
    # quadfix false positive: reports O(n*fn) for the walk times the target
    # identifiers, but each binder's targets are yielded once and membership is a
    # set: one visit per node, linear in the function.
    names = param_names(fn)
    seen = set(names)  # membership in a set, not a scan of the list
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
                if name not in seen:
                    seen.add(name)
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
# module-level statements whose bodies still define module-level functions
MODULE_BLOCKS = {
    "module",
    "block",
    "if_statement",
    "elif_clause",
    "else_clause",
    "try_statement",
    "except_clause",
    "finally_clause",
    "with_statement",
}
# calls whose result grows with their argument
SIZE_CALLS = {"len", "min", "max", "int", "abs", "isqrt", "math.isqrt", "sqrt", "math.sqrt"}
FRESH_CALL_RE = re.compile(
    r"\.(pop|popleft|popitem|read|readline)\(|\bnext\("
)  # new data each time
DEF_RE = re.compile(r"\bdef\s+(\w+)")
MAX_BINDINGS = 20  # binding sites kept per name: enough for a report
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


# ---- counting while: `i = a; while i <= n: ...; i += 1` is `for i in range(a, n + 1)` ----

COUNTING_OFFSETS = {"<": 0, "<=": 1}  # range stop = bound + offset
MUTATING_METHODS = PUSH_METHODS | POP_METHODS | {"extend", "insert", "sort", "reverse", "clear"}
BOUND_TYPES = {
    "identifier",
    "integer",
    "binary_operator",
    "unary_operator",
    "parenthesized_expression",
    "call",
}
BOUND_LEN = "len"  # the one call a bound may hold
ASSIGNING = {"assignment", "augmented_assignment", "for_statement", "for_in_clause"}
SCOPE_DECLS = {"global_statement", "nonlocal_statement"}
LOOP_STATEMENTS = {"for_statement", "while_statement"}
UNIT_STEP = "1"
COUNTING_NAME = "counting `while`"  # how its hint names the pattern
EXIT = "exit"  # the loop body returns or raises out of the function


@dataclass
class CountingWhile:
    """A counting while read as a range: `for var in range(start, stop[, step])`."""

    var: str
    start: object
    stop: str
    step: str

    def range_text(self) -> str:
        args = [ts_text(self.start), self.stop] + ([self.step] if self.step != UNIT_STEP else [])
        return f"range({', '.join(args)})"

    def step_condition(self) -> str:
        """A variable step needs a positive value: 0 never ends the while, <0 empties the range."""
        return "" if self.step.isdigit() else f" (when `{self.step}` > 0)"


def _is_pure_bound(bound) -> bool:
    """Names, int literals, arithmetic and `len(...)`: re-reading it changes nothing.
    `/` is out: a float bound makes range() raise."""
    for n in own_walk(bound):
        if not n.is_named:
            continue
        if n.type not in BOUND_TYPES and n.type != "argument_list":
            return False
        if n.type == "call" and ts_text(n.child_by_field_name("function")) != BOUND_LEN:
            return False
        if n.type == "binary_operator" and ts_text(n.child_by_field_name("operator")) == "/":
            return False
    return True


LIMIT_OPS = {"<", "<=", "!="}
FLOOR_OPS = {">", ">=", "!="}
OPPOSITE = {"<": ">=", ">=": "<", ">": "<=", "<=": ">", "==": "!=", "!=": "=="}
LOOP_EXITS = {"break_statement", "return_statement", "raise_statement"}
ASSIGNMENTS = ("assignment", "augmented_assignment")


def _counting_condition(cond):
    """`i < n`, `i <= n`, `n > i`, `n >= i` -> (i, n, offset), else None."""
    parts = comparison_parts(cond) if cond is not None else None
    if parts is None:
        return None
    left, op, right = parts
    if op in (">", ">="):
        left, op, right = right, MIRROR[op], left
    if left.type != "identifier" or not _is_pure_bound(right):
        return None
    return ts_text(left), right, COUNTING_OFFSETS[op]


def _added_operand(inner, var: str, op: str = "+"):
    """The `k` of `i += k` or `i = i + k`, else None. With op "-", of `i -= k`."""
    left, right = inner.child_by_field_name("left"), inner.child_by_field_name("right")
    if left is None or right is None or ts_text(left) != var:
        return None
    if inner.type == "augmented_assignment":
        return right if ts_text(inner.child_by_field_name("operator")) == f"{op}=" else None
    if right.type != "binary_operator" or ts_text(right.child_by_field_name("operator")) != op:
        return None
    return (
        right.child_by_field_name("right")
        if ts_text(right.child_by_field_name("left")) == var
        else None
    )


def _step_of(stmt, var: str):
    """`i += k` or `i = i + k` -> the node k: a positive int literal, or a pure
    expression such as `x` (its value is checked by the caller's hint)."""
    inner = stmt.named_children[0] if stmt.type == "expression_statement" else None
    if inner is None or inner.type not in ("augmented_assignment", "assignment"):
        return None
    step = _added_operand(inner, var)
    if step is None or step.type != "integer":
        return step if step is not None and _is_pure_bound(step) else None
    text = ts_text(step)
    return step if text.isdigit() and int(text) > 0 else None


def _init_value(node, var: str):
    """The `a` of `var = a` directly before the loop, else None."""
    prev = node.prev_named_sibling
    while prev is not None and prev.type == "comment":
        prev = prev.prev_named_sibling
    inner = (
        prev.named_children[0] if prev is not None and prev.type == "expression_statement" else None
    )
    if inner is None or inner.type != "assignment":
        return None
    left, right = inner.child_by_field_name("left"), inner.child_by_field_name("right")
    if left is None or right is None or right.type == "assignment" or ts_text(left) != var:
        return None
    return right


def _store_roots(target):
    """Names a store changes: `a = ..` -> a, `a[i] = ..` -> a, `(a, b) = ..` -> a, b."""
    if target is None:
        return
    if target.type in PATTERN_TYPES:
        for c in target.named_children:
            yield from _store_roots(c)
        return
    while target.type in ("subscript", "attribute"):
        target = target.child_by_field_name("value" if target.type == "subscript" else "object")
    if target.type == "identifier":
        yield ts_text(target)


def _changed_names(node) -> set[str]:
    """Names rebound or mutated in place anywhere in `node`."""
    names: set[str] = set()
    for n in own_walk(node):
        if n.type in ASSIGNING:
            names.update(_store_roots(n.child_by_field_name("left")))
        elif n.type == "named_expression":
            names.update(_store_roots(n.child_by_field_name("name")))
        elif n.type == "delete_statement":
            names.update(identifiers_in(n))
        elif n.type == "call":
            target = call_target(n)
            if target is not None and target[1] in MUTATING_METHODS:
                names.add(target[0])
    return names


def _refilled(node) -> set[str]:
    """Names a loop body grows or rebinds other than by popping: `extend`, `+=`,
    `insert`, `sort`, or an assignment. A pop-only body returns nothing."""
    refill_methods = MUTATING_METHODS - POP_METHODS - HEAP_POP
    names: set[str] = set()
    for n in own_walk(node):
        if n.type == "call":
            target = call_target(n)
            if target is not None and target[1] in refill_methods:
                names.add(target[0])
        elif n.type in ASSIGNING:
            names.update(_store_roots(n.child_by_field_name("left")))
    return names


def _loads(node, var: str) -> bool:
    return any(is_variable(n) and ts_text(n) == var and not is_store(n) for n in own_walk(node))


def _kills(stmt, var: str) -> bool:
    """`var = <expr not reading var>`: later reads see this value, not the loop's."""
    inner = stmt.named_children[0] if stmt.type == "expression_statement" else None
    if inner is None or inner.type != "assignment":
        return False
    left, right = inner.child_by_field_name("left"), inner.child_by_field_name("right")
    return right is not None and ts_text(left) == var and not _loads(right, var)


def _escapes_function(fn, var: str) -> bool:
    """A global/nonlocal declaration or a closure can read `var` out of sight."""
    for n in ts_walk(fn):
        declared = n.type in SCOPE_DECLS and var in identifiers_in(n)
        closure = n.type in DEF_TYPES and n.id != fn.id and var in identifiers_in(n)
        if declared or closure:
            return True
    return False


def _dead_after(node, var: str, init) -> bool:
    """No read of `var` can see its value at the end of the loop: a for would
    leave `n`, the while leaves `n + 1`. Conservative; only inside a function."""
    # quadfix false positive: reports O(n^2) for the sibling walk under the ancestor walk, but the
    # siblings of different ancestors are disjoint subtrees, and the own_walk of an enclosing loop
    # repeats at most the nesting depth (CPython allows at most 100 indentation levels): linear in
    # the function.
    cur = node
    while cur.parent is not None:
        sib = cur.next_named_sibling
        while sib is not None:
            if sib.type != "comment" and _kills(sib, var):
                return True
            if sib.type != "comment" and _loads(sib, var):
                return False
            sib = sib.next_named_sibling
        parent = cur.parent
        if parent.type == "function_definition":
            return not _escapes_function(parent, var)
        if parent.type in LOOP_STATEMENTS:  # the next iteration can read it too
            outside = [
                n for n in own_walk(parent) if not init.start_byte <= n.start_byte < node.end_byte
            ]
            if any(is_variable(n) and ts_text(n) == var and not is_store(n) for n in outside):
                return False
        cur = parent
    return False  # module level: other functions can read globals


def _stop_text(bound, offset: int) -> str:
    """`n` + 1 for `i <= n`: folded when the bound is a plain int literal."""
    text = ts_text(bound)
    if not offset:
        return text
    if bound.type == "integer" and text.isdigit():
        return str(int(text) + offset)
    return f"{text} + {offset}"


def _body_changes_bound(stmts, var: str, *exprs) -> bool:
    """The body (minus its `i += k`) rebinds `i`, or rebinds/mutates a name of the
    bound or the step."""
    names = set().union(*(identifiers_in(e) for e in exprs))
    changed = set().union(*(_changed_names(s) for s in stmts[:-1]), set())
    return var in changed or var in names or bool(changed & names)


def _read_afterwards(node, var: str, init) -> bool:
    """A read can see `var` after the loop: in its `else`, or later (see _dead_after)."""
    alt = node.child_by_field_name("alternative")
    return (alt is not None and _loads(alt, var)) or not _dead_after(node, var, init)


def counting_while(node) -> CountingWhile | None:
    """`i = a; while i < n: ...; i += k` as `for i in range(a, n, k)`, or None
    when the two can differ: `i` live afterwards, `continue` skipping the
    increment, `i` or the bound changed by the body, no `a` just before."""
    cond = _counting_condition(node.child_by_field_name("condition"))
    body = node.child_by_field_name("body")
    stmts = [c for c in body.named_children if c.type != "comment"] if body is not None else []
    if cond is None or not stmts:
        return None
    var, bound, offset = cond
    step = _step_of(stmts[-1], var)
    start = _init_value(node, var)
    if step is None or start is None or "continue" in _loop_transfers(body):
        return None
    if _body_changes_bound(stmts, var, bound, step) or _read_afterwards(node, var, start.parent):
        return None
    return CountingWhile(var, start, _stop_text(bound, offset), ts_text(step))


def _counted_limit(node, test):
    """`L` of `while i < L:` (also `i != L`) when the body only steps `i` on by literals:
    the loop runs up to L times. None when the body changes L, or steps `i` in an inner
    loop."""
    # quadfix false positive: reports O(n^2), but a node binds a few names: linear in the body.
    found = _upper_limit(test)
    if found is None:
        return None
    var, limit = found
    names = identifiers_in(limit)
    changed = {name for n in own_walk(node.child_by_field_name("body")) for name in _bound_names(n)}
    fixed = var not in names and not changed & names
    return limit if fixed and _steps_by_literals(node, var, "+") else None


def _steps_by_literals(node, var: str, op: str) -> bool:
    """Whether the loop's body changes `var` only by `var += 1` (op "+") or `var -= 1`
    (op "-"), with any literal, and not just in an inner loop."""
    # quadfix false positive: reports O(n^2), but a node binds a few names: linear in the body.
    binds = [n for n in own_walk(node.child_by_field_name("body")) if var in _bound_names(n)]
    for n in binds:
        step = _added_operand(n, var, op) if n.type in ASSIGNMENTS else None
        if step is None or not POSITIVE_INT_RE.fullmatch(ts_text(step)):
            return False
    return any(_innermost_loop(n).id == node.id for n in binds)


def _tested_above(test) -> str | None:
    """`i` of `i`, `i > 0`, `0 <= i`, `i != 0`: true until `i` comes down to a constant."""
    left, op, right = test
    if op in ("<", "<="):
        left, op, right = right, MIRROR[op], left
    above = left.type == "identifier" and op in FLOOR_OPS and (right is None or is_constant(right))
    return ts_text(left) if above else None


def _submask_of(node):
    """`mask` of a `while` that steps through its submasks, `sub = (sub - 1) & mask`, on one
    line or two, and binds neither name to anything else; None for other loops."""
    # quadfix false positive: reports O(n^2), but a node binds a few names: linear in the body.
    body = node.child_by_field_name("body")
    if body is None or b"&" not in body.text:
        return None
    bound = [(n, set(_bound_names(n))) for n in own_walk(body)]
    steps = [(n, mask) for n, names in bound if names and (mask := _submask_step(n)) is not None]
    step, mask = next(((n, m) for n, m in steps if _innermost_loop(n).id == node.id), (None, None))
    if step is None:
        return _split_submask_of(body, bound)
    var = ts_text(step.child_by_field_name("left"))
    fixed = identifiers_in(mask) | {var}
    same = {n.id for n, m in steps if ts_text(m) == ts_text(mask)}
    return mask if all(n.id in same or not names & fixed for n, names in bound) else None


def _split_submask_of(body, bound):
    """`mask` when two lines of the body make the step: `sub -= 1` and `sub &= mask`, or
    `less = sub - 1` and `sub = less & mask`. `bound`: the body's nodes and the names each
    binds. None when a name of the step is bound anywhere else."""
    # quadfix false positive: reports O(n^2), but a node binds a few names: linear in the body.
    binds = defaultdict(list)
    for n, names in bound:
        for name in names:
            binds[name].append(n)
    for n, _names in bound:
        for less, mask in _masked(n):
            var, fixed = ts_text(n.child_by_field_name("left")), identifiers_in(mask)
            pair = {b.id: b for name in (var, less) for b in binds.get(name, ())[:3]}
            if len(pair) != 2 or any(b.parent.parent.id != body.id for b in pair.values()):
                continue  # bound elsewhere too, or not on every iteration
            if {var, less} & fixed or any(name in binds for name in fixed):
                continue
            if any(_takes_one(b, less, var, mask) for b in pair.values()):
                return mask
    return None


def _masked(node) -> list[tuple[str, Any]]:
    """`sub &= mask` -> [("sub", mask)]; `sub = less & mask` -> [("less", mask), ("mask",
    less)]: either side may be the mask."""
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    if node.type == "augmented_assignment":
        op = ts_text(node.child_by_field_name("operator"))
        return [(ts_text(left), right)] if op == "&=" else []
    right = _strip_parens(right) if node.type == "assignment" and right is not None else None
    if right is None or right.type != "binary_operator" or _operands(right)[1] != "&":
        return []
    one, _op, other = _operands(right)
    return [(ts_text(one), other), (ts_text(other), one)]


def _takes_one(node, less: str, var: str, mask) -> bool:
    """`less = sub - 1`, or `sub -= 1` when `less` is `sub`. Taking off `mask` works too."""
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    if ts_text(left) != less or right is None:
        return False
    right = _strip_parens(right)
    if node.type == "augmented_assignment":
        base, op, taken = left, ts_text(node.child_by_field_name("operator"))[:-1], right
    elif right.type == "binary_operator":
        base, op, taken = _operands(right)
    else:
        return False
    return op == "-" and ts_text(base) == var and ts_text(taken) in ("1", ts_text(mask))


def _submask_step(node):
    """`mask` of `sub = (sub - 1) & mask` or `sub = (sub - mask) & mask`, else None. Not
    `sub & (sub - 1)`: that clears one bit per step."""
    if node.type != "assignment":
        return None
    var, value = ts_text(node.child_by_field_name("left")), node.child_by_field_name("right")
    value = _strip_parens(value)
    if value is None or value.type != "binary_operator" or _operands(value)[1] != "&":
        return None
    left, _op, right = _operands(value)
    for less, mask in ((left, right), (right, left)):
        less = _strip_parens(less)
        if less.type != "binary_operator" or var in identifiers_in(mask):
            continue
        base, op, taken = _operands(less)
        if op == "-" and ts_text(base) == var and ts_text(taken) in ("1", ts_text(mask)):
            return mask
    return None


def _only_narrows(source) -> bool:
    """`mask`, `full ^ mask`: over all masks these give each mask of that width once, or
    fewer bits. Not `mask | extra`."""
    return all(
        n.type != "binary_operator" or _operands(n)[1] in NARROWING_OPS for n in own_walk(source)
    )


def _counter_names(loop) -> set[str]:
    if loop.kind == "while":
        names = identifiers_in(loop.node.child_by_field_name("condition"))
        # `while True:` names its counter in `if m >= n: break`
        return names.union(*(identifiers_in(t[0]) for t in _stay_tests(loop.node)))
    return _loop_vars(loop)


def _stay_tests(loop) -> list[tuple]:
    """Comparisons that all hold as long as a `while` goes on, as (left, operator, right):
    those of its condition, and the opposite of `if i >= n: break` in its body."""
    # quadfix false positive: reports O(n^2), but a condition has a few parts.
    held = [(loop.child_by_field_name("condition"), True)]
    body = loop.child_by_field_name("body")
    held += [e for e in map(_exit_test, body.named_children if body else ()) if e is not None]
    return [t for cond, holds in held for t in _held_tests(cond, holds)]


def _exit_test(stmt) -> tuple | None:
    """What `if c: break` says about the iterations that go on: (c, False). (c, True) for
    `if c: ... else: break`; None for other statements."""
    if stmt.type != "if_statement":
        return None
    cond = stmt.child_by_field_name("condition")
    if _leaves_loop(stmt.child_by_field_name("consequence")):
        return cond, False
    others = stmt.children_by_field_name("alternative")
    if len(others) == 1 and others[0].type == "else_clause":
        return (cond, True) if _leaves_loop(others[0].child_by_field_name("body")) else None
    return None


def _leaves_loop(block) -> bool:
    last = next((c for c in reversed(block.named_children) if c.type != "comment"), None)
    return last is not None and last.type in LOOP_EXITS


def _held_tests(cond, holds: bool) -> list[tuple]:
    """Comparisons that hold when `cond` is true (`a and i < n`) or false (`a or i >= n`):
    both give (i, "<", n). A plain `i` that is true gives (i, "!=", None)."""
    found, work = [], [(cond, holds)]
    while work:
        node, holds = work.pop()
        node = _strip_parens(node)
        if node.type == "not_operator":
            work.append((node.child_by_field_name("argument"), not holds))
        elif node.type == "boolean_operator":
            if ts_text(node.child_by_field_name("operator")) == ("and" if holds else "or"):
                work.append((node.child_by_field_name("left"), holds))
                work.append((node.child_by_field_name("right"), holds))
        elif node.type == "comparison_operator" and len(node.children) == 3:
            left, op, right = node.children
            op = op.type if holds else OPPOSITE.get(op.type)
            found.append((left, op, right))
        elif node.type == "identifier" and holds:
            found.append((node, "!=", None))
    return found


def _upper_limit(test):
    """`i < n`, `n >= i`, `i != n` -> (i, n), else None."""
    left, op, right = test
    if op in (">", ">="):
        left, op, right = right, MIRROR[op], left
    limits = right is not None and left.type == "identifier" and op in LIMIT_OPS
    return (ts_text(left), right) if limits else None


def _innermost_loop(node):
    while node.type not in ("for_statement", "while_statement"):
        node = node.parent
    return node


def _counts_to_power(loop) -> bool:
    return loop.kind == "while" and any(_is_power_of(f) for f in loop.factors)


def _loop_var(loop) -> str:
    """The variable a for or counting while steps, else ''."""
    if loop is None:
        return ""
    if loop.counting is not None:
        return loop.counting.var
    return loop.var if loop.kind == "for" else ""


def _range_view(loop):
    """(first argument, argument count) of a `for ... in range(...)` or a
    counting while, else None."""
    if loop.counting is not None:
        return loop.counting.start, 2 + (loop.counting.step != UNIT_STEP)
    if loop.kind != "for":
        return None
    header = loop.node.child_by_field_name("right")
    if not (header.type == "call" and ts_text(header.child_by_field_name("function")) == "range"):
        return None
    args = positional_args(header)
    return (args[0], len(args)) if args else None


def _scan_body(loop) -> str:
    """The loop body's text; a counting while without its `i += k`."""
    body = loop.node.child_by_field_name("body")
    if loop.counting is None:
        return ts_text(body)
    stmts = [c for c in body.named_children if c.type != "comment"]
    return " ".join(ts_text(c) for c in stmts[:-1])


# Wrappers that keep "a part of v" a part of v: enumerate(v), range(len(v)), ...
PART_WRAPPERS = {"enumerate", "reversed", "sorted", "list", "tuple", "set", "iter", "len", "range"}
# Methods whose result is made of v's own elements (not something larger).
PART_METHODS = {"items", "keys", "values", "copy", "split", "rsplit", "splitlines"}
# Builtins that walk their one iterable once: map(f, v), filter(f, v).
PART_ITERATORS = frozenset({"map", "filter"})
# An f that costs at most one walk of its item: map(int, v), not map(a.index, v).
CHEAP_CONVERTERS = {"int", "float", "str", "bool", "repr", "hash", "abs", "ord", "chr"}
CHEAP_FUNCTIONS = frozenset(CHEAP_CONVERTERS | LINEAR_BUILTINS | {"len"})


def part_root(node, iterators: frozenset[str] = frozenset()) -> str | None:
    """The variable `node` is a part of: `v`, `v.attr`, `v[i]`, `v[i:]`,
    `v.items()`, `enumerate(v)`, `range(len(v))`; None if it is not clearly one.
    With `iterators`, from CallGraph.iterators(), also `map(int, v)`.
    Conservative: an unknown call or operator means "not a part"."""
    while node is not None:
        kind = node.type
        if kind == "identifier":
            return ts_text(node)
        if kind == "attribute":
            node = node.child_by_field_name("object")
        elif kind == "subscript":
            node = node.child_by_field_name("value")
        elif kind == "parenthesized_expression" and node.named_child_count == 1:
            node = node.named_children[0]
        elif kind == "call":
            node = _call_part(node, iterators)
        else:
            return None
    return None


def _is_cheap(func, iterators: frozenset[str]) -> bool:
    """Whether calling `func` on an item costs at most a walk of it: `None` (filter),
    `int`, `str.strip`. An unknown function may scan anything: not cheap."""
    if func.type == "attribute":
        return ts_text(func.child_by_field_name("object")) == "str" and "str" in iterators
    return func.type == "none" or ts_text(func) in CHEAP_FUNCTIONS & iterators


def _call_part(node, iterators: frozenset[str]):
    """The node a part-preserving call is a part of: `v.items()` -> v,
    `enumerate(v)` -> v, `range(len(v))` -> len(v), `map(int, v)` -> v; None for
    any other call."""
    func, args = node.child_by_field_name("function"), positional_args(node)
    if func.type == "attribute" and ts_text(func.child_by_field_name("attribute")) in PART_METHODS:
        return func.child_by_field_name("object")

    # map(f, v) only: map(f, v, w) also walks w, and a `*` hides how many there are
    if func.type == "identifier" and ts_text(func) in PART_ITERATORS & iterators:
        single = len(args) == 2 and args[1].type != "list_splat"
        return args[1] if single and _is_cheap(args[0], iterators) else None

    if not (func.type == "identifier" and ts_text(func) in PART_WRAPPERS and args):
        return None

    # only range(len(v)): range(i) counts to the VALUE i (triangular),
    # range(k, len(v)) is bounded by v but range(len(v), n) is not
    if ts_text(func) == "range" and not (
        len(args) == 1
        and args[0].type == "call"
        and ts_text(args[0].child_by_field_name("function")) == "len"
    ):
        return None
    return args[0]


def _loop_vars(loop) -> set[str]:
    return set(re.findall(r"[A-Za-z_]\w*", loop.var))


def _rebinds(loop, name: str) -> bool:
    """Whether the loop body rebinds `name` (then it is no longer the element)."""
    # quadfix false positive: reports hidden set() copies, but each set holds the names of one
    # assignment target and the loop visits every node of the body once, so the work is linear in
    # the body. Replacing `name in set(...)` with a generator was measured slower when the name is
    # found.
    if loop.kind != "for":
        return False  # a comprehension variable cannot be assigned
    body = loop.node.child_by_field_name("body")
    for n in own_walk(body):
        if n.type in ("assignment", "augmented_assignment", "named_expression"):
            left = n.child_by_field_name("left") or n.child_by_field_name("name")
            if name in set(target_identifiers(left)):
                return True
        elif n.type in ("for_statement", "for_in_clause") and name in set(
            target_identifiers(n.child_by_field_name("left"))
        ):
            return True
    return False


def is_part_of_loop_var(expr, loop, iterators: frozenset[str] = frozenset()) -> str | None:
    """The loop variable `expr` is a part of, if `expr` is a part of the element
    the loop is currently on (and the body never rebinds that variable).

    Work over such a part, summed over every iteration, is the size of the data
    the loop walks, not one full pass per iteration."""
    if loop is None or loop.kind not in ("for", "comprehension", MAPPED) or not loop.var:
        return None
    root = part_root(expr, iterators)
    if root is None or root not in _loop_vars(loop) or _rebinds(loop, root):
        return None
    return root


RECURSION_CAVEAT = "the bound ignores the recursion"
WHILE_CAVEAT = "while-loop trip counts are assumed to be ~n"
ENUMERATION_CAVEAT = "a lower bound"
BRANCH_CAVEAT = "calls itself more than once per level"
REPEAT_CAVEAT = "asks for the same result twice per level"
PARAM_SCAN_CAVEAT = "a pass each if it is a list"
# caveats that say the bound may be too low (tools/tree_pipeline/crosscheck.py)
UNDERCOUNT_CAVEATS = (
    RECURSION_CAVEAT,
    WHILE_CAVEAT,
    ENUMERATION_CAVEAT,
    REPEAT_CAVEAT,
    PARAM_SCAN_CAVEAT,
)
MAPPERS = ("map", "filter")  # call their first argument once per item
KEYED = ("sorted", "min", "max")  # call their `key=` once per item
ITEM_CALLERS = frozenset(MAPPERS + KEYED)
MAPPED = "map"  # LoopInfo.kind of either's loop; its node is the iterable
SCANNERS = ("index", "count")  # methods that walk the sequence: `map(a.index, xs)`
REPEATERS = ("repeat", "itertools.repeat")  # `map(f, xs, repeat(ys))`: ys on every call
MAX_POWER = 16  # `n**e`, `repeat=e`: a larger literal counts as this many factors
MIN_ENUMERATION = 2  # factors for an enumeration of unknown width: a lower bound
MAX_BRANCHES = 20  # self-calls compared pairwise per function
MAX_CHAINS = 8  # costs kept per function for its callers, the longest first
CALLEE_HINT = (
    "{callee} (line {at}) walks the same data on every pass -> call it once before the "
    "loop, or keep its result up to date"
)


def is_constant(node) -> bool:
    """No variable in *node*, builtin wrappers aside: `3`, `range(9)`, `(0, 1)`."""
    return not any(is_variable(n) and ts_text(n) not in PART_WRAPPERS for n in ts_walk(node))


def _range_limit(header):
    """The one argument that sizes a `range(...)` header, or None when two do:
    `range(0, n)` -> n, `range(n, 0, -1)` -> n, `range(i * i, n, i)` -> None."""
    if header.type != "call" or ts_text(header.child_by_field_name("function")) != "range":
        return None
    args = positional_args(header)
    if len(args) == 3 and not is_constant(args[2]):
        return None
    sized = [a for a in args[:2] if not is_constant(a)]
    return sized[0] if len(sized) == 1 else None


EXPONENTIAL = "2^"  # the factor of `range(1 << k)` is "2^k"
GROWING_OPS = {"+", "-", "*", "//"}  # an exponent built with these still grows with its names


# submasks of each of 2^k masks: 3^k in all, so 1.5^k per mask on average
SUBMASKS = "1.5^"
MASK_PAIRS = "3^"
SUBMASK_CAVEAT = "2^n for n bits set"
NARROWING_OPS = {"&", "^", "-"}  # `full ^ mask`, `full & ~mask`: another mask of that width


def _is_power_of(text: str) -> bool:
    return text.startswith((EXPONENTIAL, SUBMASKS))


def _size_of(text: str) -> str:
    """`2^k` -> `k`, `k` -> `k`."""
    return text.rpartition("^")[2] if _is_power_of(text) else text


def _joined_powers(powers: list[str]) -> list[str]:
    """[2^n, 1.5^n] -> [3^n]; 1.5^n alone is shown as the 2^n it stays below."""
    left, joined = Counter(powers), []
    for text in [p for p in powers if p.startswith(SUBMASKS)]:
        base = EXPONENTIAL + _size_of(text)
        paired = left[base] > 0
        left[base] -= paired
        left[text] -= 1
        joined.append((MASK_PAIRS if paired else EXPONENTIAL) + _size_of(text))
    return sorted([*left.elements(), *joined])


def _cost_size(factors) -> int:
    """How far a cost grows, to compare two: [n, n] -> 2, [2^n] above any power of n."""
    return sum(factor_degree(getattr(f, "text", f)) for f in factors)


def _wrapped_range(header):
    """`reversed(range(n))` -> `range(n)`; any other header as it is."""
    if header.type != "call" or ts_text(header.child_by_field_name("function")) not in PAIRING:
        return header
    args = positional_args(header)
    inner = args[0] if len(args) == 1 and args[0].type == "call" else None
    is_range = inner is not None and ts_text(inner.child_by_field_name("function")) == "range"
    return inner if is_range else header


def _operands(node):
    """(left, operator, right) of a binary operator."""
    return (
        node.child_by_field_name("left"),
        ts_text(node.child_by_field_name("operator")),
        node.child_by_field_name("right"),
    )


def _leading_term(node):
    """`n * n // 2 + 1` -> `n * n`: additive terms and literal divisors dropped."""
    while True:
        if node.type == "parenthesized_expression" and node.named_child_count == 1:
            node = node.named_children[0]
            continue
        if node.type != "binary_operator":
            return node
        left, op, right = _operands(node)
        if op in ("+", "-"):
            node = right if left.type == "integer" else left
        elif op in ("//", ">>") and right.type == "integer":
            node = left
        else:
            return node


def product_terms(node) -> list:
    """The factors of a product: `n * k` -> [n, k], `n**2` -> [n, n], `n` -> [n]."""
    terms: list = []
    node = _leading_term(node)
    while node.type == "binary_operator":
        left, op, right = _operands(node)
        exponent = _int_literal([right]) if op == "**" else None
        if exponent is not None:
            return terms + [left] * min(exponent, MAX_POWER)
        if op != "*":
            break
        terms.append(right)
        node = left
    return [*terms, node]


@dataclass(frozen=True)
class Factor:
    """One size a cost multiplies, and the variables of the function it comes from:
    `for x in rows[i]` -> ("n", {rows, i})."""

    text: str
    sources: frozenset[str]
    number: bool = False  # a count (`range(k)`), not the length of some data


@dataclass
class HelperCall:
    """A call to a function of the same module: `rec(0)`, `[find(x) for x in a]`,
    `map(find, a)`, `sorted(a, key=find)`."""

    name: str
    node: object
    loops: list  # the enclosing loops it runs once per iteration of
    target: Any  # the definition it calls
    items: list | None = None  # the iterables of `map(f, xs, ys)`, one per parameter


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
    counting: CountingWhile | None = None
    factors: tuple[str, ...] = ("n",)  # one per size multiplied: range(n * k) -> ("n", "k")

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
    # canonical pattern tags (mechanisms.py keys), for probe routing
    tags: list = field(default_factory=list)
    # the called function whose own bound this one repeats, None when the cost is here
    inherited: str | None = None


def format_bound(factors: list[str], log: bool) -> str:
    if not factors:
        return "O(log n)" if log else "O(1)"
    counts = Counter(f for f in factors if not _is_power_of(f))
    parts = []
    for name in sorted(counts, key=lambda s: (s != "n", s)):
        parts.append(name if counts[name] == 1 else f"{name}^{counts[name]}")
    parts += _joined_powers([f for f in factors if _is_power_of(f)])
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
    # quadfix false positive: reports O(n^2) for the list comprehension inside the while loop, but
    # every node is pushed once, so the comprehensions together touch each node's children once:
    # linear in the tree.
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        kids = n.children
        if kids:  # leaves are most nodes: skip building the list
            stack.extend([c for c in reversed(kids) if c.type not in DEF_TYPES])


def line_of(node) -> int:
    return node.start_point[0] + 1


# ---- power-of-two modulo -> bit mask ------------------------------------------

MASK_HINT = (
    "`{x} % {m}` with a power-of-two modulus -> `{x} & ((1 << {y}) - 1)`; "
    "same result for ints, negatives included, and no division"
)

# Canonical pattern tags (mechanisms.py PATTERN_AFFINITY keys) and the fix
# hint each carries. One classification serves the hint text, the library
# evidence suffix and AIR.tags, so they can never disagree.
PAIRWISE_HINTS = {
    "pair_sum": (
        "pair-sum test: a dict of complements finds it in one pass "
        "(mind pair order and floats, see two_sum_guarded)"
    ),
    "pair_eq": (
        "pairwise equality: a set/dict finds it in one pass (mind "
        "hashability and NaN, see dup_guarded)"
    ),
    "pair_generic": (
        "pairwise scan: consider sorting + two pointers, hashing, or a monotonic stack/deque"
    ),
}
SHIFT_QUEUE_WHY = ".pop(0) / .insert(0, ...) shifts every later element"
SHIFT_INDEX_WHY = ".pop(i) / .insert(i, ...) shifts every later element"
HIDDEN_FIXES = {
    "membership": "keep a set alongside (or instead of) the list",
    # Only pop(0) / insert(0, ...) is a queue. An arbitrary index needs a
    # position structure or a rebuild; a deque does not make it O(1).
    "shift": "use collections.deque (popleft/appendleft)",
    "shift_index": (
        "deque only helps at index 0; at an arbitrary index keep a "
        "position dict/set or rebuild the list once"
    ),
    "aggregate": (
        "maintain the aggregate incrementally (running total, prefix "
        "sums, or a monotonic deque for max/min)"
    ),
    "copy": (
        "hoist the copy out of the loop if its input does not change, "
        "or iterate over the original (indices, itertools.islice) "
        "instead of copying"
    ),
    "scan": "keep a dict of positions/counts",
    "concat": (
        'collect the pieces in a list, then `b"".join(pieces)` / `tuple(pieces)` once; '
        "a list grows in place with append/extend"
    ),
}
HIDDEN_FALLBACK_FIX = "avoid repeating it inside the loop"

# a list copied at every level of a recursion that shrinks its input by a constant
REST_COPY_WHY = "copies the rest of the sequence at every recursive call"
GROWN_COPY_WHY = "copies everything built so far at every recursive call"
RECURSION_FIXES = {
    REST_COPY_WHY: "pass an index instead of a shorter copy, or use a loop",
    GROWN_COPY_WHY: "append to one list passed along, or use a loop",
}

BRANCH_HINT = (
    "`{call}`: the function calls itself more than once per level, about 2^n calls -> "
    "keep each result by its arguments (functools.cache) or fill a table bottom-up"
)

REPEAT_HINT = (
    "`{call}` is computed more than once per level, and so is everything below it -> "
    "keep it in a variable"
)
WALK_BACK_HINT = (
    "`{var}` walks back after a swap, so the loop runs up to n^2 times -> sorted(), or "
    "bisect.insort for a list kept sorted"
)

# itertools enumerators: walking every arrangement is what a counting identity
# replaces (det_leibniz, nthperm_scan). `product` alone is too common a name to
# trust bare: it counts only as `itertools.product` or imported from itertools.
ITERTOOLS = "itertools"
ENUMERATORS = frozenset(
    {"permutations", "combinations", "combinations_with_replacement", "product"}
)
BARE_ENUMERATORS = ENUMERATORS - {"product"}
ENUMERATOR_BYTES = tuple(name.encode() for name in ENUMERATORS)  # the precheck reads raw bytes
ENUMERATION_HINT = (
    "`{call}` enumerates every arrangement -> count them with an identity "
    "(math.comb, math.perm, factorials) or eliminate instead of enumerating"
)


def _itertools_names(body) -> dict[str, str]:
    """Local name -> itertools name, e.g. `from itertools import product as p` -> {"p": "product"}."""
    # quadfix false positive: reports O(n*body), but the inner loop runs over one import
    # statement's own names: each name is visited once, linear in the function.
    names = {}
    for n in own_walk(body):
        module = n.child_by_field_name("module_name") if n.type == "import_from_statement" else None
        if module is None or ts_text(module) != ITERTOOLS:
            continue
        for item in n.children_by_field_name("name"):
            alias = item.child_by_field_name("alias") if item.type == "aliased_import" else None
            original = item.child_by_field_name("name") if alias is not None else item
            names[ts_text(alias if alias is not None else item)] = ts_text(original)
    return names


def enumerator_nodes(body) -> list:
    """(call node, itertools name) for calls to itertools enumerators."""
    # most functions name no enumerator: one substring test skips both tree walks
    text = body.text
    if not any(name in text for name in ENUMERATOR_BYTES):
        return []
    local = {k: v for k, v in _itertools_names(body).items() if v in ENUMERATORS}
    local.update({name: name for name in BARE_ENUMERATORS})
    qualified = {f"{ITERTOOLS}.{name}" for name in ENUMERATORS}
    calls = []
    for n in own_walk(body):
        callee = n.child_by_field_name("function") if n.type == "call" else None
        text = ts_text(callee) if callee is not None else ""
        if text in local or text in qualified:
            calls.append((n, local.get(text, text.rpartition(".")[2])))
    return calls


def enumeration_shape(name: str, call) -> tuple[list, int | None]:
    """(iterables, tuple width) of an enumerator call, None for a width that is not a
    literal: `combinations(a, 2)` -> ([a], 2), `permutations(a)` -> ([a], None)."""
    args, width = positional_args(call), enumeration_width(name, call)
    pools = args if name == "product" else args[:1]
    if width is None:
        return pools, 1 if name == "product" else None
    return pools, _int_literal([width])


def enumeration_width(name: str, call):
    """The node that sets the tuples' width: `k` of `combinations(a, k)`, `product(a, repeat=k)`."""
    args = positional_args(call)
    if name != "product" and len(args) > 1:
        return args[1]
    keyword = "repeat" if name == "product" else "r"
    for k in call.child_by_field_name("arguments").named_children:
        if k.type == "keyword_argument" and ts_text(k.child_by_field_name("name")) == keyword:
            return k.child_by_field_name("value")
    return None


def enumeration_calls(body) -> list[tuple[int, str]]:
    """(line, callee) for calls to itertools enumerators, e.g. (4, "permutations")."""
    return [
        (line_of(n), ts_text(n.child_by_field_name("function")))
        for n, _name in enumerator_nodes(body)
    ]


def hidden_pattern(h: dict) -> str | None:
    """The canonical pattern tag of a hidden cost, or None when the matrix
    has no measured affinity for it."""
    if "membership" in h["why"]:
        return "membership"
    if "shifts" in h["why"]:
        return "shift"
    if h["why"] in (CONCAT_WHY, GROWN_COPY_WHY):
        return "concat"
    if h["why"] == REST_COPY_WHY:
        return "copy"
    if AGGREGATE_RE.match(h["code"]):
        return "aggregate"
    if "slice" in h["why"] or "walks" in h["why"]:
        return "copy"
    if "scans" in h["why"]:
        return "scan"
    return None


def _place_and_fix(why: str, pattern: str | None) -> tuple[str, str]:
    """Where a hidden cost repeats and what removes it, for its hint."""
    if why == SHIFT_INDEX_WHY:
        return "inside a loop", HIDDEN_FIXES["shift_index"]
    if why in RECURSION_FIXES:
        return "at every recursive call", RECURSION_FIXES[why]
    if why == INT_QUOTIENT_WHY:
        return "on ints of about n digits", BIG_INT_FIXES[why]
    if why in (INT_GROWTH_WHY, INT_TOWER_WHY):
        return "on an int longer at every step", BIG_INT_FIXES[why]
    return "inside a loop", HIDDEN_FIXES.get(pattern or "", HIDDEN_FALLBACK_FIX)


def pattern_evidence(pattern: str | None) -> str:
    """' (library corpus: ...)' suffix for a hint, from the mechanism matrix;
    empty when the library evidence is too spread to name a direction."""
    confidence = pattern_confidence(pattern) if pattern else None
    return f" ({confidence})" if confidence else ""


def _strip_parens(node):
    while node is not None and node.type == "parenthesized_expression" and node.named_children:
        node = node.named_children[0]
    return node


# ---- accumulation by concatenation: `out += piece`, `out = out + piece` ---------

CONCAT_WHY = "`+` copies everything accumulated so far"
STR_KIND = "str"
CONCAT_CTORS = {"bytes": "bytes", "str": STR_KIND, "tuple": "tuple", "list": "list"}
CONCAT_LITERALS = {"tuple": "tuple", "list": "list", "list_comprehension": "list"}


def _concat_kind(expr) -> str | None:
    """Sequence type an expression visibly has: `b""` -> bytes, `(x,)` -> tuple,
    `list(a)` -> list; None when the text does not say."""
    expr = _strip_parens(expr)
    if expr is None:
        return None
    if expr.type == "concatenated_string":
        expr = expr.named_children[0]
    if expr.type == "string":
        prefix = ts_text(expr.children[0]).lower()  # `rb"`, `f'`, `"`
        return "bytes" if "b" in prefix else STR_KIND
    if expr.type == "call":
        return CONCAT_CTORS.get(ts_text(expr.child_by_field_name("function")))
    return CONCAT_LITERALS.get(expr.type)


def _plus_operands(node) -> list:
    """`out + a + (b + c)` -> [out, a, b, c]."""
    operands, work = [], [node]
    while work:
        n = _strip_parens(work.pop())
        if n.type == "binary_operator" and ts_text(n.child_by_field_name("operator")) == "+":
            work += [n.child_by_field_name("right"), n.child_by_field_name("left")]
        else:
            operands.append(n)
    return operands


@dataclass
class Concat:
    """One `name += piece` or `name = ... + name + ...` statement."""

    name: str
    pieces: list  # the other operands
    augmented: bool
    in_place: bool  # `s += p`, `s = s + p`: CPython resizes a str with one reference


def _concat_of(node) -> Concat | None:
    """The accumulation an assignment node makes, or None. A piece that reads the
    accumulator (`s = s + s`) may double it, which copies O(final size): not one."""
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    if left is None or right is None or left.type != "identifier":
        return None
    name = ts_text(left)
    if node.type == "augmented_assignment":
        if ts_text(node.child_by_field_name("operator")) != "+=":
            return None
        found = Concat(name, [right], augmented=True, in_place=True)
    else:
        operands = _plus_operands(right)
        own = [i for i, n in enumerate(operands) if n.type == "identifier" and ts_text(n) == name]
        if len(operands) < 2 or len(own) != 1:
            return None
        head = _strip_parens(_strip_parens(right).child_by_field_name("left"))
        first = head.type == "identifier" and ts_text(head) == name
        pieces = operands[: own[0]] + operands[own[0] + 1 :]
        found = Concat(name, pieces, augmented=False, in_place=first)
    if any(name in identifiers_in(p) for p in found.pieces):
        return None
    return found


# ---- ints that outgrow a machine word: `r *= i`, `r = r * 10 + d` ----------------

INT_GROWTH_WHY = "works on every digit of an int that keeps growing"
INT_QUOTIENT_WHY = "divides factorials, ints of about n digits"
INT_TOWER_WHY = "builds a power tower, each value as long as the last one is large"
BIG_INT_FIXES = {
    INT_GROWTH_WHY: (
        "one power or shift where it fits, else combine halves (divide and conquer); "
        "math.prod is no faster"
    ),
    INT_QUOTIENT_WHY: "math.comb(n, r) or math.perm(n, r)",
    INT_TOWER_WHY: (
        "for the result mod m, pow(a, e, m) at each level with the exponent reduced mod phi(m) "
        "(generalized Euler theorem); the exact value is out of reach beyond a few levels"
    ),
}
INT_TOWER_CAVEAT = "a power tower grows faster than 2^n"
INT_FACTOR_CAVEAT = "the factors are taken as ints; a product of floats is linear"
# an array has a few axes, whatever its size: `for d in x.shape: size *= d`
AXES_RE = re.compile(r"(?:.*[._])?(?:shape|dims)", re.S)
PAIRING = {"enumerate", "zip", "reversed", "sorted"}
SHRINKING = {"%=", "//=", "&=", ">>=", "/="}


def _sum_terms(node) -> list:
    """`(x << 3) + (x << 1) | b` -> [x << 3, x << 1, b]."""
    terms, work = [], [node]
    while work:
        n = _strip_parens(work.pop())
        if n.type == "binary_operator" and _operands(n)[1] in ("+", "-", "|"):
            work += [_operands(n)[2], _operands(n)[0]]
        else:
            terms.append(n)
    return terms


def _multiplier(term, name: str):
    """What a term multiplies `name` by: `x * 10` -> `10`, `x << k` -> the whole term, which
    only an int allows; None for any other term."""
    if term.type != "binary_operator":
        return None
    left, op, right = _operands(term)
    left, right = _strip_parens(left), _strip_parens(right)
    if op == "*" and ts_text(right) == name:
        left, right = right, left
    if ts_text(left) != name or name in identifiers_in(right):
        return None
    return {"*": right, "<<": term}.get(op)


def _int_growth(node) -> tuple[str, list, bool] | None:
    """(name, multipliers, whether something is added) of an update that makes an int longer
    by a constant factor or more, None for any other statement."""
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    if left is None or right is None or left.type != "identifier":
        return None
    name = ts_text(left)
    if node.type == "augmented_assignment":
        op = ts_text(node.child_by_field_name("operator"))
        grows = op in ("*=", "<<=") and name not in identifiers_in(right)
        return (name, [right if op == "*=" else node], False) if grows else None
    return _int_expression(name, _strip_parens(right))


def _int_expression(name: str, right) -> tuple[str, list, bool] | None:
    """_int_growth for the right side of `name = ...`."""
    if right.type != "binary_operator" or name not in identifiers_in(right):
        return None
    base, op, exponent = _operands(right)
    if op == "**":  # t = a ** t
        tower = ts_text(_strip_parens(exponent)) == name and name not in identifiers_in(base)
        tower &= base.type != "float" and ts_text(base) not in ("0", "1")
        return (name, [right], False) if tower else None

    terms = _sum_terms(right)
    own = [t for t in terms if name in identifiers_in(t)]
    multipliers = [_multiplier(t, name) for t in own]
    return None if None in multipliers else (name, multipliers, len(own) < len(terms))


def _is_axes(node) -> bool:
    return AXES_RE.fullmatch(ts_text(node)) is not None


def _is_elements(header) -> bool:
    """`a`, `a[1:]`, `zip(a, b)`: a loop over items that may be ints."""
    if header.type == "call":
        paired = ts_text(header.child_by_field_name("function")) in PAIRING
        return paired and all(_is_elements(a) for a in positional_args(header))
    return header.type in ("identifier", "attribute", "subscript") and not _is_axes(header)


def _is_int_items(data) -> bool:
    """Not `len(x) for x in a`, a count with few factors, nor `x / m for x in a`."""
    if data.type not in ("generator_expression", "list_comprehension"):
        return True
    item = _strip_parens(data.child_by_field_name("body"))
    if item.type == "call":
        return ts_text(item.child_by_field_name("function")) == "int"
    return item.type != "binary_operator" or _operands(item)[1] != "/"


def _multiplied_data(call):
    """What `math.prod(a)` or `reduce(mul, a)` multiplies, else None."""
    func, args = ts_text(call.child_by_field_name("function")), positional_args(call)
    if func in ("prod", "math.prod") and args:
        return args[0]
    if func not in ("reduce", "functools.reduce") or len(args) < 2:
        return None
    body = args[0].child_by_field_name("body") if args[0].type == "lambda" else None
    if body is None:
        return args[1] if ts_text(args[0]) in ("mul", "operator.mul") else None
    product = body.type == "binary_operator" and _operands(body)[1] == "*"
    return args[1] if product else None


def _is_growth(node) -> bool:
    return node.type == "assignment" and _int_growth(node) is not None


def _is_int_only(node) -> bool:
    """`x << 3`, `x <<= 1`, `a ** t`: grows whatever int it starts from."""
    return node.type == "augmented_assignment" or (
        node.type == "binary_operator" and _operands(node)[1] in ("<<", "**")
    )


def _is_tower(node) -> bool:
    return node.type == "binary_operator" and _operands(node)[1] == "**"


def _starts_as_int(nodes: list) -> bool:
    """Bound to an int literal, and to nothing else."""
    values = [n.child_by_field_name("right") for n in nodes if n.type == "assignment"]
    return (
        bool(nodes)
        and len(values) == len(nodes)
        and all(v is not None and v.type == "integer" for v in values)
    )


def _is_factorial(node) -> bool:
    func = node.child_by_field_name("function") if node.type == "call" else None
    return func is not None and ts_text(func) in ("factorial", "math.factorial")


def _bound_names(node):
    """Names a node (re)binds: assignment and walrus targets, loop variables."""
    if node.type in ("assignment", "augmented_assignment", "for_statement", "for_in_clause"):
        return target_identifiers(node.child_by_field_name("left"))
    if node.type == "named_expression":
        return target_identifiers(node.child_by_field_name("name"))
    return ()


def _pads_only(cond, name: str) -> bool:
    """`while len(s) % k:` and `while len(s) < 8:` stop after a bounded pad."""
    reads = identifiers_in(cond)
    return name in reads and (reads <= {name, "len"} or b"%" in cond.text)


# ---- copies at every level of a recursion: `f(a[1:])`, `[x] + f(rest)` ----------

REST_SLICE_RE = re.compile(r"[1-9]\d*\s*:|:\s*-\s*[1-9]\d*")  # `1:`, `:-1`
POSITIVE_INT_RE = re.compile(r"[1-9]\d*")
# what a name is bound to; the spaces keep them apart from any identifier
STEP, REST, CAPTURE, OTHER = "a step", "a rest", "a capture", "any other"
START = "a start"


def _is_rest_slice(node) -> bool:
    """`a[1:]`, `a[:-1]`: a copy of all but a constant number of elements."""
    if node.type != "subscript":
        return False
    subs = node.children_by_field_name("subscript")
    return (
        len(subs) == 1
        and subs[0].type == "slice"
        and REST_SLICE_RE.fullmatch(ts_text(subs[0])) is not None
    )


def _constant_step(node) -> str | None:
    """ "-" for `n - 1`, "+" for `i + 1`, else None."""
    if node.type != "binary_operator":
        return None
    op = ts_text(node.child_by_field_name("operator"))
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    constant = POSITIVE_INT_RE.fullmatch(ts_text(right)) is not None
    return op if op in ("-", "+") and left.type == "identifier" and constant else None


def _pattern_bindings(pattern, node):
    """(name, kind, node) for each name a target or `case` pattern binds: the starred
    one of `x, *rest` is a copy of the rest."""
    for n in ts_walk(pattern):
        if n.type != "identifier":
            continue
        star = n.parent.type in ("list_splat_pattern", "splat_pattern")
        yield ts_text(n), REST if star else CAPTURE, node


def _recursion_bindings(node):
    """(name, kind, node) for each name the node binds, see _constant_step and REST."""
    if node.type == "case_pattern" and node.parent.type == "case_clause":
        return list(_pattern_bindings(node, node))
    if node.type == "assignment" and node.child_by_field_name("right") is not None:
        left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
        if left.type in ("pattern_list", "tuple_pattern", "list_pattern"):
            return [
                (name, kind if kind == REST else OTHER, n)
                for name, kind, n in _pattern_bindings(left, node)
            ]
        right = _strip_parens(right)
        kind = REST if _is_rest_slice(right) else STEP if _constant_step(right) == "-" else OTHER
        return [(name, kind, node) for name in target_identifiers(left)]
    return [(name, OTHER, node) for name in _bound_names(node)]


def _self_argument(node):
    """A call argument's value: `a[1:]` for both `f(a[1:])` and `f(a=a[1:])`."""
    return _strip_parens(
        node.child_by_field_name("value") if node.type == "keyword_argument" else node
    )


def _built_from(node) -> list | None:
    """What a visible list, tuple, bytes or str is built from by copying: `[x] + acc` and
    `[x, *acc]` -> [.., acc]; None for any other expression."""
    if node.type in ("list", "tuple"):
        return [c.named_children[0] for c in node.named_children if c.type == "list_splat"]
    operands = _plus_operands(node)
    return operands if any(_concat_kind(n) for n in operands) else None


def _grows(arg, names: dict) -> bool:
    """`[x] + acc`: an argument longer than the parameter or pattern name it is built from."""
    parts = _built_from(arg) or ()
    return any(
        n.type == "identifier" and names.get(ts_text(n), (OTHER,))[0] == CAPTURE for n in parts
    )


def _enclosing_sum(node, tops: dict):
    """The outermost `+` chain or list display a call is a direct part of, else None.
    `tops` remembers the chains climbed, so a long chain is climbed once."""
    path = []
    while node.id not in tops:
        path.append(node.id)
        parent = node.parent
        is_sum = parent.type == "binary_operator" and (
            ts_text(parent.child_by_field_name("operator")) == "+"
        )
        if not (is_sum or parent.type in ("parenthesized_expression", "list_splat")):
            splat = node.type == "list_splat" and parent.type in ("list", "tuple")
            tops[node.id] = parent if splat else node
            break
        node = parent
    top = tops[node.id]
    tops.update(dict.fromkeys(path, top))
    return top


# ---- recursions that branch: `f(n - 1) + f(n - 2)` ------------------------------

LEAVING = {"return_statement", "raise_statement", "continue_statement", "break_statement"}
ALTERNATIVES = {"if_statement", "conditional_expression", "try_statement"}
UNDO_METHODS = {"remove", "discard", "pop"}
CARRYING_OPS = {"|", "^"}
SPLATS = {"list_splat", "dictionary_splat"}


def _carried_parts(node) -> list:
    """What an expression keeps whole while adding to it: `used | {r}`, `used.union(b)`,
    `{*used, r}`, `[r] + used` -> [.., used]. Not `t.left | x`, a part of `t`."""
    if node.type in ("set", "dictionary"):
        return [c.named_children[0] for c in node.named_children if c.type in SPLATS]
    if node.type == "call":
        func = node.child_by_field_name("function")
        is_union = func.type == "attribute" and _called_name(func) == "union"
        return [func.child_by_field_name("object")] if is_union else []
    if not _is_carrying(node):
        return _built_from(node) or []

    parts, work = [], [node]
    while work:
        n = _strip_parens(work.pop())
        if _is_carrying(n):
            work += [n.child_by_field_name("right"), n.child_by_field_name("left")]
        else:
            parts.append(n)
    return parts


def _is_carrying(node) -> bool:
    """`a | b`, `a ^ b`."""
    return (
        node.type == "binary_operator"
        and ts_text(node.child_by_field_name("operator")) in CARRYING_OPS
    )


def _carries(arg, param: str) -> bool:
    """`f(i + 1, used | {r})`: the parameter handed on whole, so `i` still sets the depth."""
    return any(n.type == "identifier" and ts_text(n) == param for n in _carried_parts(arg))


CONSUMERS = {"pop", "popleft", "read", "readline"}  # each call returns the next piece
REFILLS = {"append", "add"}
SEARCHES = {"find", "index", "rfind", "rindex"}


def _sum_head(node) -> tuple[Any, str]:
    """The first term of a sum and the sign after it: `i + len(w)` -> (`i`, "+"). No sign
    when something else is added, it may build a string or a list: `path + "." + name`."""
    sign, counts = "", True
    while node.type == "binary_operator":
        op = ts_text(node.child_by_field_name("operator"))
        if op not in ("+", "-"):
            break
        term = node.child_by_field_name("right")
        counts &= op == "-" or term.type == "integer" or ts_text(term).startswith("len(")
        node, sign = _strip_parens(node.child_by_field_name("left")), op
    return node, sign if counts else ""


def _moves(node, var: str) -> str | None:
    """ "+" for `i += 1`, "-" for `i -= 1`, `i = i - 1` and `i = max(i - 1, 0)`."""
    if node.type not in ("assignment", "augmented_assignment"):
        return None
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    if right is None or ts_text(left) != var:
        return None
    if node.type == "augmented_assignment":
        op = ts_text(node.child_by_field_name("operator"))
        return {"+=": "+", "-=": "-"}.get(op) if POSITIVE_INT_RE.fullmatch(ts_text(right)) else None
    if right.type == "call" and ts_text(right.child_by_field_name("function")) == "max":
        args = positional_args(right)
        right = next((a for a in args if _constant_step(a)), right)
    step = _constant_step(right)
    return step if step and ts_text(right.child_by_field_name("left")) == var else None


def _swaps_at(node, var: str) -> bool:
    """`a[i - 1], a[i] = a[i], a[i - 1]`: two items trade places, one of them at `var`."""
    if node.type != "assignment" or node.child_by_field_name("left").type != "pattern_list":
        return False
    left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
    if right is None or right.type != "expression_list":
        return False
    targets = [ts_text(n) for n in left.named_children]
    return (
        all(n.type == "subscript" for n in left.named_children)
        and targets == [ts_text(n) for n in reversed(right.named_children)]
        and any(ts_text(n.child_by_field_name("subscript")) == var for n in left.named_children)
    )


def _walks_back(loop) -> str | None:
    """The index of a gnome sort: tested by the `while`, moved on in one place and back
    next to a swap in another. A step back alone is a parser putting a character back."""
    # quadfix false positive: reports O(n^2), but a condition tests a few names: linear in the body.
    names = {ts_text(n) for n in own_walk(loop.child_by_field_name("condition")) if is_variable(n)}
    statements = [
        n.named_children[0]
        for n in own_walk(loop.child_by_field_name("body"))
        if n.type == "expression_statement" and n.named_children
    ]
    return next((var for var in sorted(names) if _goes_both_ways(var, statements)), None)


def _goes_both_ways(var: str, statements: list) -> bool:
    swaps = {n.parent.parent.id for n in statements if _swaps_at(n, var)}
    moves = [(_moves(n, var), n.parent.parent.id) for n in statements] if swaps else []
    back = any(way == "-" and block in swaps for way, block in moves)
    return back and any(way == "+" for way, _block in moves)


def _index_origin(node, name: str) -> str:
    """What a binding makes of an index: STEP for `j += 1` and `j = s.find(x)`, START for
    `j = 0`, the other name in `j = p + 1`, else OTHER."""
    if _moves(node, name):
        return STEP
    right = node.child_by_field_name("right")
    if node.type != "assignment" or right is None:
        return OTHER
    right = _strip_parens(right)
    if right.type == "integer" or _is_search(right):
        return START if right.type == "integer" else STEP
    head, _sign = _sum_head(right)
    return ts_text(head) if head.type == "identifier" else OTHER


def _is_search(node) -> bool:
    """`s.find(x)`, `a.index(x)`."""
    func = node.child_by_field_name("function") if node.type == "call" else None
    if func is None or func.type != "attribute":
        return False
    return ts_text(func.child_by_field_name("attribute")) in SEARCHES


def _exclusive(parent, one, other) -> bool:
    """Whether two children of `parent` are alternatives: `if` and `else`, two `case`s."""
    if one.type == other.type == "case_clause":
        return True
    if parent.type not in ALTERNATIVES:
        return False
    if parent.type == "conditional_expression":  # `x if c else y`: c runs with either
        return parent.named_children[1].id not in (one.id, other.id)
    if parent.type == "try_statement":
        return "except_clause" in (one.type, other.type)
    condition = parent.child_by_field_name("condition")
    return condition is None or condition.id not in (one.id, other.id)


def _both_run(first, second) -> bool:
    """Whether one pass through the function can reach both nodes, `first` earlier in the
    source: not in two branches, and nothing leaves between them."""
    above = {}
    node = first
    while node is not None:
        above[node.id] = node
        node = node.parent
    other = second
    while other.parent.id not in above:
        other = other.parent
    shared = other.parent

    node = first
    while True:
        last = node.named_children[-1] if node.type == "block" else node
        if last.type in LEAVING:
            return False
        if node.parent.id == shared.id:
            return not _exclusive(shared, node, other)
        node = node.parent


def _pow2_exponent(node):
    """Exponent text `y` when `node` is `1 << y` or `2 ** y` (parens allowed), else None."""
    node = _strip_parens(node)
    if node is None or node.type != "binary_operator":
        return None
    op = node.child_by_field_name("operator")
    left = _strip_parens(node.child_by_field_name("left"))
    right = node.child_by_field_name("right")
    if op is None or left is None or right is None or left.type != "integer":
        return None
    lit, optext = ts_text(left), ts_text(op)
    if (optext, lit) in (("<<", "1"), ("**", "2")):
        return _compact(_strip_parens(right))
    return None


def pow2_mods(root):
    """(node, x, m, y) for `x % (1 << y)`, `x % (2 ** y)`, `x %= ...`; format strings are skipped."""
    found = []
    for n in own_walk(root):
        if n.type == "binary_operator":
            op = n.child_by_field_name("operator")
            if op is None or ts_text(op) != "%":
                continue
            left, right = n.child_by_field_name("left"), n.child_by_field_name("right")
            if left.type in ("string", "concatenated_string"):  # "%d" % (1 << y) is formatting
                continue
        elif n.type == "augmented_assignment":
            op = n.child_by_field_name("operator")
            if op is None or ts_text(op) != "%=":
                continue
            left, right = n.child_by_field_name("left"), n.child_by_field_name("right")
        else:
            continue
        y = _pow2_exponent(right)
        if y is not None:
            found.append((n, _compact(left), _compact(right), y))
    return found


# ---- swap idioms (XOR, tuple, temporary) -------------------------------------

SWAP_XOR = "xor"
SWAP_TUPLE = "tuple"
SWAP_TEMP = "temp"
SWAP_BLOCKS = {"block", "module"}
ORDERING = {"<", ">", "<=", ">="}
ELEMENT_RE = re.compile(r"([A-Za-z_]\w*)\[[\w+-]+\]")  # `a[j+1]`, not `m[i][j]` or `a[j // 2]`
SUBSCRIPT_NAME_RE = re.compile(r"\b([A-Za-z_]\w*)\[")  # every `name[` in a comparison
SORT_HINT = (
    "swap-based comparison sort over `{base}` -> `sorted({base})` or `{base}.sort()` is "
    "O(n log n); counting sort is O(n + range) for bounded ints"
)
TEMP_HINT = (
    "swap of `{x}` and `{y}` through a temporary -> `{x}, {y} = {y}, {x}` "
    "(when the temporary is dead afterwards)"
)
XOR_HINT = (
    "XOR swap of `{x}` and `{y}` -> `{x}, {y} = {y}, {x}`; XOR zeroes the value "
    "when both are the same element, and fails on non-ints"
)


def _compact(node) -> str:
    return "".join(ts_text(node).split())


def _assignment(stmt):
    """(left, right) of the statement `left = right` or `left ^= right`, else None."""
    if stmt.type != "expression_statement" or not stmt.named_children:
        return None
    node = stmt.named_children[0]
    if node.type not in ("assignment", "augmented_assignment"):
        return None
    right = node.child_by_field_name("right")
    if right is None:
        return None
    op = node.child_by_field_name("operator")
    return node.child_by_field_name("left"), right, (ts_text(op) if op is not None else "=")


def _pair(node) -> tuple[str, str] | None:
    """(x, y) for `x, y` (tuple, list or bare), else None."""
    if node.type not in ("pattern_list", "tuple_pattern", "expression_list", "tuple"):
        return None
    parts = [_compact(c) for c in node.named_children]
    return (parts[0], parts[1]) if len(parts) == 2 else None


def _tuple_swap(first):
    """(x, y, kind) for `x, y = y, x`, else None."""
    left, right, op = first
    pair = _pair(left) if op == "=" else None
    if pair is None or _pair(right) != pair[::-1] or pair[0] == pair[1]:
        return None
    return (*pair, SWAP_TUPLE)


def _triple_swap(stmts: list, i: int):
    """(x, y, kind) for three statements swapping through XOR or a temporary, else None."""
    parts = [_assignment(s) for s in stmts[i : i + 3]]
    if len(parts) < 3 or None in parts:
        return None
    (a1, b1, o1), (a2, b2, o2), (a3, b3, o3) = [(_compact(a), _compact(b), o) for a, b, o in parts]
    # x ^= y; y ^= x; x ^= y
    if {o1, o2, o3} == {"^="} and (a2, b2) == (b1, a1) and (a3, b3) == (a1, b1) and a1 != b1:
        return a1, b1, SWAP_XOR
    # t = x; x = y; y = t
    if {o1, o2, o3} == {"="} and (a3, b3) == (b2, a1) and b1 == a2 and a1 not in (a2, b2):
        return a2, b2, SWAP_TEMP
    return None


def _swap_at(stmts: list, i: int):
    """(x, y, kind) when stmts[i:] starts a swap of two distinct places, else None."""
    first = _assignment(stmts[i])
    if first is None:
        return None
    return _tuple_swap(first) or _triple_swap(stmts, i)


def swaps_in(block):
    """Every swap (statement node, x, y, kind) among the statements of one block."""
    stmts = [c for c in block.named_children if c.type != "comment"]
    for i, stmt in enumerate(stmts):
        found = _swap_at(stmts, i)
        if found is not None:
            yield (stmt, *found)


def _same_array(x: str, y: str) -> str | None:
    """`a` when x and y are two elements `a[..]` of one list."""
    mx, my = ELEMENT_RE.fullmatch(x), ELEMENT_RE.fullmatch(y)
    return mx.group(1) if mx and my and mx.group(1) == my.group(1) else None


def _swap_scan(body) -> tuple[list, set[str]]:
    """(swap blocks, every array compared with an ordering operator) in one walk
    over the body: one membership test per candidate, not a body walk per one."""
    compared: set[str] = set()
    blocks = []
    for n in own_walk(body):
        if n.type in SWAP_BLOCKS:
            blocks.append(n)
        elif n.type == "comparison_operator" and any(c.type in ORDERING for c in n.children):
            compared.update(SUBSCRIPT_NAME_RE.findall(ts_text(n)))
    return blocks, compared


# node types AIRExtractor._visit_node acts on; every other node only has its children visited
_VISIT_HOOKS = (
    DEF_TYPES
    | COMPREHENSIONS
    | {
        "for_statement",
        "while_statement",
        "try_statement",
        "assignment",
        "augmented_assignment",
        "call",
        "comparison_operator",
        "subscript",
    }
)


class AIRExtractor:
    """AIR for one function (or the top-level code of a module) from its
    tree-sitter node: loop nest with extents (comprehensions included), state
    variables, container push/pop sites, the amortization rule, hidden linear
    work inside loops, and pattern-based optimization hints. Nested functions
    and classes are not entered; they are analyzed on their own, and the
    cost of a function of the same module also counts where this one calls it.
    A lambda is entered only where it runs once per item: `sorted(a, key=lambda x: ...)`."""

    def __init__(self, node, name: str | None = None, graph: CallGraph | None = None):
        self.root = node
        self.graph = graph if graph is not None else CallGraph(node)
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
        self.paid: list[str] = []  # hidden costs that are the loop's own data, walked once
        self.nested_parts = False
        self.heap = False
        self.heap_in_loop = False
        self.has_try = False
        self.recursive = False
        self.enumerations: list[tuple[int, str]] = []  # itertools enumerator calls, set by run()
        self.enumerators: dict[int, str] = {}  # call node id -> itertools name
        self.enumerated: list[tuple[str, str]] = []  # (enumerator with no fixed power, count)
        self._updated: set[str] | None = None  # names changed in place, once asked for
        self._powers: bool | None = None  # whether the code holds `<<` or `**`
        self.helper_calls: list[HelperCall] = []
        self.item_names: list[tuple[str, Any]] = []  # a mapped lambda's parameter -> its iterable
        self.reaches_cycle = False  # recurses, or calls a function that does
        self.passes: list[dict] = []  # one linear pass over an argument, outside any loop
        self.inherited: list[tuple[int, str]] = []  # (factors, callee) of calls outside loops
        self.callee_hints: list[str] = []
        self._chains: list[tuple[Factor, ...]] | None = None  # see caller_chains
        self._origins: dict[str, frozenset[str]] | None = None
        self._drawn: set[str] | None = None
        self._varying: dict[int, set[str]] = {}  # loop index -> names it rebinds
        self.self_calls: list = []
        self.looped_calls: set[int] = set()  # node ids of self-calls a loop repeats
        self.branching: Any = None  # a self-call that is not the only one of its level
        self.repeated: Any = None  # a self-call whose result the level already had
        self.walk_backs: list[tuple[int, str]] = []  # (line, index) of gnome sorts
        self.level_copies: set[tuple[int, str]] = set()  # (node id, why) already in hidden
        self.calls_recursive: list[str] = []  # functions called that recurse
        self.called: list[tuple[list[LoopInfo], list[Factor]]] = []  # (loops, factors) per call
        self.caveats: list[str] = []
        self._starts: dict[str, list] | None = None  # name -> its bindings, see _bindings
        self._shrunk: dict[str, list] | None = None  # name -> `name %= m`, `name //= k`, ...
        self._exit_tails: dict[tuple[int, int], tuple[dict[int, int], list]] = {}

    # -- pre-passes -----------------------------------------------------------
    def _walk(self):
        for child in self.body.children:
            if child.type not in DEF_TYPES:
                yield from own_walk(child)

    def _walk_entered(self):
        """`_walk`, and the bodies of the lambdas that run once per item."""
        # quadfix false positive: reports O(n^2), but each lambda body is walked once:
        # linear in the function.
        if "lambda" not in ts_text(self.root):
            yield from self._walk()
            return
        stack = [self._walk()]
        while stack:
            for n in stack.pop():
                yield n
                func = _called_per_item(n)[0] if n.type == "call" else None
                if func is not None and func.type == "lambda":
                    stack.append(own_walk(func.child_by_field_name("body")))

    def _sequence_params(self) -> set[str]:
        """Parameters used as sequences: len(p), enumerate(p), p[...], `for x in p`,
        `map(f, p)`."""
        seq = set()
        for n in self._walk_entered():
            if n.type == "call":
                func = n.child_by_field_name("function")
                if func.type == "attribute":  # p.append(...): a method called on p
                    obj = func.child_by_field_name("object")
                    if (
                        obj.type == "identifier"
                        and ts_text(func.child_by_field_name("attribute")) in SEQUENCE_METHODS
                    ):
                        seq.add(ts_text(obj))
                    continue
                seq |= _walked_names(n)
            elif n.type == "subscript":
                value = n.child_by_field_name("value")
                if value.type == "identifier":
                    seq.add(ts_text(value))
            elif n.type in ("for_statement", "for_in_clause"):
                right = n.child_by_field_name("right")
                if right is not None and right.type == "identifier":
                    seq.add(ts_text(right))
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
            # an unknown assignment (a call result) says nothing: keep the known
            # kind instead of erasing it (the old code dropped the name)
            if kind is None:
                continue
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

    def _factors(self, header, kind: str) -> tuple[str, ...]:
        """One extent per size the loop multiplies: `range(n * k)` -> ("n", "k")."""
        if kind == "while":
            return self._while_factors(header)

        # `for p in combinations(a, 2)`: as many iterations as tuples
        if self.enumerators:
            for n in own_walk(header):
                if n.id in self.enumerators:
                    return tuple(self._enumerator_factors(n))
        # most headers hold no product: one substring test skips the walks
        power = self._has_powers()
        header = _wrapped_range(header)
        limit = _range_limit(header) if power or b"*" in header.text else None
        if power and limit is not None and (sizes := self._power_factors(limit)):
            return sizes
        terms = product_terms(limit) if limit is not None else []
        if len(terms) < 2:
            return (self._extent(header),)
        return tuple(self._extent(t) for t in terms if not is_constant(t))

    def _while_factors(self, condition) -> tuple[str, ...]:
        """~n iterations, or 2^n when it counts up to `1 << n`, down from it, or walks
        submasks."""
        loop = condition.parent
        limits = self._while_limits(loop)
        sizes = self._power_factors(limits[0]) if limits else ()
        if not sizes and (mask := _submask_of(loop)) is not None:
            submasks = self._submask_size(mask)
            sizes = (submasks,) if submasks is not None else ()
        return sizes or (self._extent(condition),)

    def _while_limits(self, loop) -> list:
        """The powers a counting `while` runs up to, or starts from when it counts down.
        Empty when it also counts to something else, `i < len(a)`: that may be smaller."""
        # quadfix false positive: reports O(n^2), but a loop has a few tests.
        if not self._has_powers() or loop.child_by_field_name("body") is None:
            return []
        powers = []
        for test in _stay_tests(loop):
            limit, counts = self._test_limit(loop, test)
            if limit is not None and self._power_factors(limit):
                powers.append(limit)
            elif counts:
                return []
        return powers

    def _test_limit(self, loop, test) -> tuple[Any, bool]:
        """How often `test` lets the loop run, None if unknown, and whether it surely stops
        a counter: `i != k` may never do so."""
        limit = _counted_limit(loop, test)
        if limit is not None:
            return limit, test[1] != "!=" or is_constant(limit)
        var = _tested_above(test)
        if var is None or not _steps_by_literals(loop, var, "-"):
            return None, False
        return self._start_before(loop, var), True

    def _start_before(self, loop, var: str):
        """The one value `var` is set to outside the loop, else None."""
        body = loop.child_by_field_name("body")
        starts = [
            n
            for n in self._bindings().get(var, [])
            if not body.start_byte <= n.start_byte < body.end_byte
        ]
        if len(starts) != 1 or starts[0].type != "assignment" or var in self.params:
            return None
        plain = ts_text(starts[0].child_by_field_name("left")) == var
        return starts[0].child_by_field_name("right") if plain else None

    def _submask_size(self, mask) -> str | None:
        """How many submasks: "2^n", or "1.5^n" on average when a loop around takes `mask`
        from all 2^n. None when they are at most n: masks from `range(len(a))`, or fixed."""
        # quadfix false positive: reports O(n^2), but the stack is at most the nesting depth
        # (CPython allows at most 100 indentation levels).
        known = self._power_size(mask)
        if known is not None:
            return known
        value = self._only_value(ts_text(mask)) if mask.type == "identifier" else None
        source = _strip_parens(mask if value is None else value)
        names = identifiers_in(source)
        if "len" in names or _pow2_exponent(_strip_parens(_leading_term(source))) is not None:
            return None
        if not any(self._is_local(n) for n in names):
            return None  # a literal or a module constant

        for loop in reversed(self.stack):
            if not names & _counter_names(loop):
                continue
            power = next((f for f in loop.factors if f.startswith(EXPONENTIAL)), None)
            if power is not None:
                return (SUBMASKS if _only_narrows(source) else EXPONENTIAL) + _size_of(power)
            if _range_view(loop) is not None:
                return None
        self.caveats.append(
            f"line {line_of(mask)}: submasks of `{ts_text(mask)[:60]}`: {SUBMASK_CAVEAT}"
        )
        return EXPONENTIAL + "n"

    def _power_factors(self, limit) -> tuple[str, ...]:
        """`k * (1 << n)` -> ("k", "2^n"); () for a limit with no such power."""
        terms = product_terms(limit)
        sizes = [self._power_size(t) for t in terms]
        if not any(sizes):
            return ()
        return tuple(
            size or self._extent(t)
            for t, size in zip(terms, sizes, strict=True)
            if not is_constant(t)
        )

    def _has_powers(self) -> bool:
        """`1 << n` or `2 ** n` somewhere: most functions skip the search for one."""
        if self._powers is None:
            text = self.root.text
            self._powers = b"<<" in text or b"**" in text
        return self._powers

    def _power_size(self, term) -> str | None:
        """ "2^n" for `1 << n` or `2 ** n`, also through a name (`full = 1 << n`), when it
        grows with the input. None for `1 << 16` and `1 << n.bit_length()`."""
        term = _strip_parens(term)
        if term.type == "identifier":
            value = self._only_value(ts_text(term))
            term = _strip_parens(_leading_term(value)) if value is not None else term
        if _pow2_exponent(term) is None:
            return None
        exponent = _strip_parens(_operands(term)[2])
        return EXPONENTIAL + self._extent(exponent) if self._grows_with_input(exponent) else None

    def _only_value(self, name: str):
        """What a local is set to, None unless one assignment sets it."""
        nodes = self._bindings().get(name, []) if name not in self.params else []
        if name in self._updated_names() or len(nodes) != 1 or nodes[0].type != "assignment":
            return None
        left = nodes[0].child_by_field_name("left")
        return nodes[0].child_by_field_name("right") if ts_text(left) == name else None

    def _updated_names(self) -> set[str]:
        """Names changed in place, `n -= 1`: _bindings leaves these out. Built once."""
        # quadfix false positive: reports O(n^2), but a node binds a few names: linear in the
        # function.
        if self._updated is None:
            self._updated = {
                name
                for n in self._walk()
                if n.type == "augmented_assignment"
                for name in _bound_names(n)
            }
        return self._updated

    def _grows_with_input(self, exponent) -> bool:
        """Built from parameters, `len(...)` and names set to a `len(...)`. A name from
        elsewhere may be a logarithm: `for level in range(bits): ... range(1 << level)`."""
        if is_constant(exponent):
            return False
        for n in own_walk(exponent):
            if n.type == "call" and ts_text(n.child_by_field_name("function")) != "len":
                return False
            if n.type == "binary_operator" and _operands(n)[1] not in GROWING_OPS:
                return False
        return all(self._is_input_size(name) for name in identifiers_in(exponent) - {"len"})

    def _is_input_size(self, name: str) -> bool:
        if name in self.params:
            return name not in self._bindings() and name not in self._updated_names()
        value = self._only_value(name)
        is_call = value is not None and value.type == "call"
        return is_call and ts_text(value.child_by_field_name("function")) == "len"

    def _enumerator_factors(self, call) -> list[str]:
        """`combinations(a, 2)` -> [n, n]; `product(a, b)` -> [n, n]. An unknown width
        counts as MIN_ENUMERATION factors, `permutations(a)` and `product(a, repeat=n)`
        as 2^n; both are caveated."""
        name = self.enumerators[call.id]
        pools, power = enumeration_shape(name, call)

        # a constant pool gives a constant number of tuples, unless `repeat` grows
        sized = [a for a in pools if not is_constant(a)]
        if not sized and (name != "product" or power is not None):
            return []
        if power is None or power > MAX_POWER or any(a.type == "list_splat" for a in pools):
            return self._open_enumeration(name, call)
        # a bare name is iterated here, so it is a sequence whatever else uses it
        factors = ["n" if a.type == "identifier" else self._extent(a) for a in sized] * power

        # pairs within each row: the rows' sizes sum to n, so one factor is the walk
        loop = self.stack[-1] if self.stack else None
        if factors and is_part_of_loop_var(sized[0], loop, self.graph.iterators()) is not None:
            self.nested_parts = True
            factors.pop()
        return factors

    def _open_enumeration(self, name: str, call) -> list[str]:
        """The factors of an enumerator with no fixed power of n, and its caveat's text."""
        size = self._exponential_width(name, call)
        factors = ["n"] * MIN_ENUMERATION if size is None else [EXPONENTIAL + size]
        self.enumerated.append((name, format_bound(factors, False)[2:-1]))
        return factors

    def _exponential_width(self, name: str, call) -> str | None:
        """The size in the exponent: all n of `permutations(a)`, k of `product(a, repeat=k)`.
        None for `combinations(a, k)`: a power of n for each k."""
        width = enumeration_width(name, call)
        if name == "permutations" and width is None:
            return "n"
        if name == "product" and width is not None and self._grows_with_input(width):
            return self._extent(width)
        return None

    # -- traversal ----------------------------------------------------------
    def visit(self, node):
        """Depth-first, in source order, on an explicit work stack: a deeply
        nested expression (`x + x + ...` 3000 times) cannot overflow the
        interpreter stack. An item is a node to visit or an action that
        opens or closes a loop around the nodes scheduled between them."""
        work = [node]
        pop, extend, node_class = work.pop, work.extend, type(node)
        while work:
            item = pop()
            if type(item) is not node_class:  # a loop open/close action
                item()
            elif item.type in _VISIT_HOOKS:
                self._visit_node(item, work)
            else:  # most nodes: nothing to record, only children to visit
                extend(reversed(item.named_children))

    def _visit_node(self, node, work: list) -> None:
        t = node.type
        if t in DEF_TYPES:
            return
        if t == "for_statement":
            self._loop(
                work,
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
                work,
                node,
                "while",
                node.child_by_field_name("condition"),
                [node.child_by_field_name("body")],
                node.child_by_field_name("alternative"),
            )
            return
        if t in COMPREHENSIONS:
            self._comprehension(node, work)
            return
        if t == "try_statement":
            self.has_try = True
        elif t in ("assignment", "augmented_assignment"):
            self.states.update(target_identifiers(node.child_by_field_name("left")))
            self._concat(node)
            self._big_int(node)
        elif t == "call":
            self._record_call(node)
            self._item_function(node, work)
        elif t == "comparison_operator":
            self._membership(node)
        elif t == "subscript":
            sub = node.child_by_field_name("subscript")
            if sub is not None and sub.type == "slice" and not slice_is_constant(sub):
                self._hidden(node, "slice copies its elements", node.child_by_field_name("value"))
        work.extend(reversed(node.named_children))

    def _new_loop(self, node, kind, header, var="") -> LoopInfo:
        factors = self._factors(header, kind)
        back = _walks_back(node) if kind == "while" else None
        if back is not None:
            factors += ("n",)
            self.walk_backs.append((line_of(node), back))
        info = LoopInfo(
            len(self.loops),
            kind,
            len(self.stack),
            self.stack[-1] if self.stack else None,
            ts_text(header),
            format_bound(list(factors), False)[2:-1],
            node,
            var,
            line_of(node),
            counting=counting_while(node) if kind == "while" else None,
            factors=factors,
        )
        iterators = self.graph.iterators()
        root = is_part_of_loop_var(header, info.parent, iterators) if kind != "while" else None
        if root is not None:
            info.amortized = True
            info.reason = (
                f"line {info.line}: iterates over a part of `{root}`, the variable of "
                f"the enclosing loop (line {info.parent.line}), so over the whole "
                f"execution it walks that loop's data once, not once per iteration"
            )
            self.nested_parts = True
        self.loops.append(info)
        return info

    def _loop(self, work, node, kind, header, bodies, alternative, var=""):
        # in order: the header (a `while` tests it on every iteration, a `for` reads it
        # once), the bodies inside the loop, the else after it
        info = self._new_loop(node, kind, header, var)
        steps = [header, functools.partial(self.stack.append, info)]
        if kind == "while":
            steps.reverse()
        steps += [body for body in bodies if body is not None]
        steps.append(self.stack.pop)
        if alternative is not None:
            steps.append(alternative)
        work.extend(reversed(steps))

    def _comprehension(self, node, work: list) -> None:
        """Each `for` clause is a loop nested in the previous one; the element
        expression and `if` clauses run in the innermost one."""
        clauses = [c for c in node.named_children if c.type == "for_in_clause"]
        rest = [c for c in node.named_children if c.type != "for_in_clause"]
        steps: list = [functools.partial(self._open_clause, clause, work) for clause in clauses]
        steps += rest
        steps += [self.stack.pop] * len(clauses)
        work.extend(reversed(steps))

    def _open_clause(self, clause, work: list) -> None:
        # the clause's loop opens only after the previous clause's header ran,
        # so it nests in that clause: its header first, then the loop is entered
        header = clause.child_by_field_name("right")
        info = self._new_loop(
            clause, "comprehension", header, ts_text(clause.child_by_field_name("left"))
        )
        work.append(functools.partial(self.stack.append, info))
        work.append(header)

    def _exits_after(self, node) -> str:
        """How often `node` runs per iteration of the innermost loop.

        "once": the function then returns or raises before the loop iterates
        again; "entry": the loop then breaks, so the work runs once per entry;
        "repeat": otherwise. A later statement that may `continue` the loop
        means "repeat"; one that may `break` it weakens "once" to "entry"; a
        raise inside a `try` with handlers below the loop is caught, not an exit.
        """
        if self.stack[-1].kind == MAPPED:
            return "repeat"  # a function called once per item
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
        index, tail = self._block_exits(block, stop)
        idx = index[node.start_byte]
        # `node` itself: its own type only, its other branches are not on this path
        verdict, broke = self._jump(node.type, block, stop), False
        if verdict is None:
            verdict, broke = tail[idx + 1]
        if broke:
            weakest = "entry"
        if verdict == EXIT:
            return weakest, weakest
        return verdict, weakest

    def _jump(self, t: str, block, stop) -> str | None:
        """What a statement of type *t* in *block* does to the loop: EXIT, "repeat",
        "entry" (break) or None (falls through)."""
        if t == "return_statement" or (t == "raise_statement" and not self._caught(block, stop)):
            return EXIT
        if t in ("raise_statement", "continue_statement"):
            return "repeat"
        if t == "break_statement":
            return "entry"
        return None

    def _block_exits(self, block, stop) -> tuple[dict[int, int], list]:
        """Per block, built once: statement start byte -> position, and per position
        p the first verdict at or after p with whether a `break` can run before it.
        Each hidden call then costs O(1), not a walk of every later statement
        (k calls in one loop body walked k^2 / 2 statements)."""
        key = (block.start_byte, block.end_byte)
        cached = self._exit_tails.get(key)
        if cached is not None:
            return cached
        siblings = block.named_children
        tail: list[tuple[str | None, bool]] = [(None, False)] * (len(siblings) + 1)
        for pos in range(len(siblings) - 1, -1, -1):
            later = siblings[pos]
            verdict = self._jump(later.type, block, stop)
            if verdict is not None:
                tail[pos] = (verdict, False)
                continue
            transfers = _loop_transfers(later)
            if "continue" in transfers:
                tail[pos] = ("repeat", False)
                continue
            after, broke = tail[pos + 1]
            tail[pos] = (after, broke or "break" in transfers)
        cached = ({c.start_byte: i for i, c in enumerate(siblings)}, tail)
        self._exit_tails[key] = cached
        return cached

    @staticmethod
    def _caught(block, stop) -> bool:
        """Whether a raise in *block* lands in a handler below loop *stop*."""
        # quadfix false positive: reports O(n*stop) for the any() inside the ancestor walk, but
        # any() scans only the direct children of each try ancestor, each ancestor once: linear in
        # the nesting depth.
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

    def _hidden(self, node, why: str, operand=None):
        if not self.stack:
            if operand is not None and "copies" not in why:
                self.passes.append(dict(names=self._sources(operand)))
            return
        runs = self._exits_after(node)
        iterators = self.graph.iterators()
        root = (
            is_part_of_loop_var(operand, self.stack[-1], iterators) if operand is not None else None
        )
        if root is not None and runs == "repeat":
            # costs |part of the element| per iteration: the data walked, once overall
            self.paid.append(
                f"line {line_of(node)}: `{ts_text(node)[:60]}` works on a part of `{root}`, "
                f"the loop variable, so over all iterations it costs the size of the data "
                f"the loop walks, not a pass per iteration"
            )
            self.nested_parts = True
            return
        loops = self.stack if runs == "repeat" else self.stack[:-1] if runs == "entry" else []
        if loops:
            self.hidden.append(
                dict(
                    line=line_of(node),
                    code=ts_text(node)[:60],
                    why=why,
                    loops=tuple(l.index for l in loops),
                    names=self._sources(operand if operand is not None else node),
                )
            )

    def _repeated_loops(self, node) -> list[LoopInfo]:
        """The enclosing loops that run `node` once per iteration."""
        if not self.stack:
            return []
        runs = self._exits_after(node)
        return self.stack[:] if runs == "repeat" else self.stack[:-1] if runs == "entry" else []

    def _record_call(self, call):
        func = call.child_by_field_name("function")
        args = positional_args(call)
        if _is_factorial(call):
            self._factorial_quotient(call)
        self._product_call(call)
        if call.id in self.enumerators:
            sources = self._sources(call)
            factors = [Factor(f, sources) for f in self._enumerator_factors(call)]
            self.called.append((self._repeated_loops(call), factors))
        if func.type == "identifier":
            name = ts_text(func)
            self._module_call(name, call)
            if name in LINEAR_BUILTINS and len(args) == 1 and args[0].type not in COMPREHENSIONS:
                self._hidden(call, f"{name}() walks its whole argument", args[0])
        elif func.type == "attribute":
            attr = ts_text(func.child_by_field_name("attribute"))
            obj = func.child_by_field_name("object")
            kind = self.kinds.get(ts_text(obj)) if obj.type == "identifier" else None
            if kind != "hash":
                # with a start position the scans may share one pass: s.rfind(x, 0, i)
                whole = attr in ("rindex", "rfind") and len(args) == 1
                if whole or attr in ("index", "count", "remove"):
                    self._hidden(call, f".{attr}() scans the sequence", obj)
                elif attr == "insert":
                    why = SHIFT_QUEUE_WHY if args and ts_text(args[0]) == "0" else SHIFT_INDEX_WHY
                    self._hidden(call, why, obj)
                elif attr == "pop" and len(args) == 1 and ts_text(args[0]) != "-1":
                    why = SHIFT_QUEUE_WHY if ts_text(args[0]) == "0" else SHIFT_INDEX_WHY
                    self._hidden(call, why, obj)
            if attr == "copy":
                self._hidden(call, ".copy() copies the container", obj)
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
            self._hidden(node, "membership test on a list scans it", right)
        elif (
            ts_text(right) in self.size_params
            and ts_text(right) not in self.kinds
            and self._repeated_loops(node)
        ):
            # a set, a dict or a short string for most callers: no cost, but say so
            self.caveats.append(
                f"line {line_of(node)}: `{ts_text(node)[:60]}` in a loop is counted as "
                f"O(1): {PARAM_SCAN_CAVEAT}"
            )

    # -- accumulation by concatenation ----------------------------------------
    def _bindings(self) -> dict[str, list]:
        """Name -> the nodes that bind it to something other than itself plus a
        piece: `out = b""`, `for out in rows`. Built once, on the first candidate."""
        # quadfix false positive: reports O(n^2), but the inner loop runs over the names one
        # node binds, each visited once: linear in the function.
        if self._starts is None:
            self._starts = {}
            for n in self._walk():
                for name in _bound_names(n):
                    if n.type == "augmented_assignment" or (
                        n.type == "assignment" and _concat_of(n) is not None
                    ):
                        continue
                    self._starts.setdefault(name, []).append(n)
        return self._starts

    @staticmethod
    def _accumulator_kind(found: Concat, starts: list) -> str | None:
        """The accumulator's type: from where it starts, else from a literal piece (not
        for `+=`: a bytearray or a list takes `+= b"x"`, `+= (x,)` in place)."""
        # `lo, hi = (0, 1)` and `for hi in (0, 1)` bind elements, not the tuple
        whole = [
            n.child_by_field_name("right")
            for n in starts
            if n.type == "assignment" and n.child_by_field_name("left").type == "identifier"
        ]
        kinds = {_concat_kind(right) for right in whole} - {None}
        if not kinds and not found.augmented:
            kinds = {_concat_kind(p) for p in found.pieces} - {None}
        return kinds.pop() if len(kinds) == 1 else None

    def _concat(self, node) -> None:
        """`out += piece` copies `out` when it is bytes, a tuple, or a list or str
        in a form that cannot grow in place: a hidden cost if `out` keeps growing."""
        found = _concat_of(node) if self.stack else None
        if found is None:
            return
        starts = self._bindings().get(found.name, [])
        kind = self._accumulator_kind(found, starts)
        in_place = {"list": found.augmented, STR_KIND: found.in_place}
        if kind is None or in_place.get(kind, False):
            return
        if self._grows(found.name, starts):
            self._hidden(node, CONCAT_WHY)

    def _grows(self, name: str, starts: list) -> bool:
        """Whether some enclosing loop grows `name`: not one that rebinds it (the
        size restarts), has a constant header, or only pads it."""
        # quadfix false positive: reports O(n^2) for the bindings inside the loop over the
        # stack, but the stack is at most the nesting depth (CPython allows at most 100
        # indentation levels): linear in the bindings.
        for loop in reversed(self.stack):
            node: Any = loop.node
            if any(node.start_byte <= s.start_byte < node.end_byte for s in starts):
                return False
            if loop.kind == "while":
                if not _pads_only(node.child_by_field_name("condition"), name):
                    return True
            elif not is_constant(node.child_by_field_name("right")):
                return True
        return False

    # -- ints that keep growing -----------------------------------------------
    def _big_int(self, node) -> None:
        """`r *= i`, `r = r * 10 + d`: n steps on an int of up to n digits."""
        found = _int_growth(node) if self.stack else None
        if found is None:
            return
        name, multipliers, adds = found
        # what else binds it: `r = 0`, `r %= m`
        resets = [n for n in self._bindings().get(name, []) if not _is_growth(n)]
        products = [m for m in multipliers if not _is_int_only(m)]
        if products and not (
            all(self._is_int_factor(m, adds) for m in products) and _starts_as_int(resets)
        ):
            return
        if self._outgrows(name, resets + self._shrinks().get(name, [])):
            self._hidden(node, INT_TOWER_WHY if _is_tower(multipliers[0]) else INT_GROWTH_WHY)
            if any(self._reads_elements(m) for m in products):
                self._assume_ints(node)

    def _is_int_factor(self, node, adds: bool) -> bool:
        """`i`, `n - i` with `i` from a `range`, an item `x` or `a[i]` of a list, or the
        base of `r * 10 + d`. A bare `r *= 2` is mostly a delay or a size that stops early."""
        if node.type == "integer":
            return adds and ts_text(node) not in ("0", "1")
        if node.type == "call" and ts_text(node.child_by_field_name("function")) == "int":
            return self._reads_elements(node)
        counters = {_loop_var(l) for l in self.stack if _range_view(l) is not None}
        if counters.isdisjoint(identifiers_in(node)) and not self._reads_elements(node):
            return False
        return self._annotated_floats().isdisjoint(self._parameters_of(node)) and all(
            n.type in ("identifier", "integer", "parenthesized_expression", "subscript")
            or (n.type == "binary_operator" and _operands(n)[1] in ("+", "-", "*"))
            for n in ts_walk(node)
            if n.is_named
        )

    def _reads_elements(self, node) -> bool:
        """`x` of `for x in a`, or `a[i]`."""
        items: set[str] = set()
        for loop in self.stack:
            header = loop.node.child_by_field_name("right") if loop.kind == "for" else None
            if header is not None and _is_elements(header):
                items.update(target_identifiers(loop.node.child_by_field_name("left")))
        return any(
            n.type == "subscript" or (n.type == "identifier" and ts_text(n) in items)
            for n in own_walk(node)
        )

    def _annotated_floats(self) -> set[str]:
        """Parameters whose annotation names float: `a: list[float]`."""
        # quadfix false positive: reports O(n^2), but each parameter's names are read once.
        if self.root.type != "function_definition":
            return set()
        return {
            name
            for p in self.root.child_by_field_name("parameters").named_children
            if (kind := p.child_by_field_name("type")) is not None and "float" in ts_text(kind)
            for name in identifiers_in(p)
        }

    def _assume_ints(self, node) -> None:
        self.caveats.append(f"line {line_of(node)}: `{ts_text(node)[:60]}`: {INT_FACTOR_CAVEAT}")

    def _product_call(self, call) -> None:
        """`math.prod(a)`, `reduce(mul, a)`: the same running product, inside C."""
        data = _multiplied_data(call)
        if data is None or _is_fixed_size(data) or _is_axes(data) or not _is_int_items(data):
            return
        if not self._annotated_floats().isdisjoint(self._parameters_of(data)):
            return
        self._big_int_cost(call, INT_GROWTH_WHY, self._sources(data))
        self._assume_ints(call)

    def _big_int_cost(self, node, why: str, names: frozenset[str]) -> None:
        """A cost of n^2 in one expression, once per iteration of the loops around it."""
        loops = self._repeated_loops(node)
        at = tuple(l.index for l in loops)
        self.hidden.append(
            dict(line=line_of(node), code=ts_text(node)[:60], why=why, loops=at, names=names)
        )
        self.called.append((loops, [Factor("n", names)] * 2))

    def _shrinks(self) -> dict[str, list]:
        """Name -> the statements that cut it down in place. Built once."""
        if self._shrunk is None:
            self._shrunk = {}
            for n in self._walk():
                if n.type == "augmented_assignment" and (
                    ts_text(n.child_by_field_name("operator")) in SHRINKING
                ):
                    name = ts_text(n.child_by_field_name("left"))
                    self._shrunk.setdefault(name, []).append(n)
        return self._shrunk

    def _outgrows(self, name: str, resets: list) -> bool:
        """Whether a loop over the input grows `name`: a `for`, or a `while` that counts.
        Any other `while` may run once per digit: `while n: r = r * 10 + n % 10; n //= 10`."""
        # quadfix false positive: reports O(n^2), but the stack is at most the nesting depth
        # (CPython allows at most 100 indentation levels): linear in the bindings.
        for loop in reversed(self.stack):
            node: Any = loop.node
            if any(node.start_byte <= s.start_byte < node.end_byte for s in resets):
                return False
            if loop.counting is not None:
                return True
            if loop.kind == "while":
                return False
            if not _is_fixed_size(node.child_by_field_name("right")):
                return True
        return False

    def _factorial_quotient(self, call) -> None:
        """`factorial(n) // factorial(r)`: long division of two ints of about n digits."""
        parent = call.parent
        if parent.type != "binary_operator" or _operands(parent)[1] not in ("//", "/"):
            return
        left, _op, right = _operands(parent)
        if left.id != call.id or is_constant(call.child_by_field_name("arguments")):
            return
        if not any(_is_factorial(n) for n in own_walk(right)):
            return
        if self.graph.lookup(self.root, "factorial") is not None:
            return
        names = self._sources(call.child_by_field_name("arguments"))
        self._big_int_cost(parent, INT_QUOTIENT_WHY, names)

    # -- recursion ------------------------------------------------------------
    def _module_call(self, name: str, call) -> None:
        """Remember a call to a function of this module, a self-call apart."""
        target = self.graph.lookup(self.root, name)
        if target is None:
            return
        if name == self.short_name and not _is_method(self.root):
            self.recursive = True
            self.self_calls.append(call)
            if self._repeated_loops(call):
                self.looped_calls.add(call.id)
            return
        self.helper_calls.append(HelperCall(name, call, self._repeated_loops(call), target))

    def _item_function(self, call, work: list) -> None:
        """`map(f, xs)` and `sorted(xs, key=f)` call `f` once per item, like
        `[f(x) for x in xs]`: a loop over the first iterable that is not a `repeat(...)`."""
        func, items = _called_per_item(call)
        if func is None or self.graph.lookup(self.root, _called_name(call)) is not None:
            return
        walked = next((i for i in items if _repeated(i) is None), None)
        if walked is None or any("splat" in i.type for i in items):
            return

        if func.type == "identifier":
            self._mapped_helper(ts_text(func), call, walked, items)
        elif func.type == "lambda":
            self._mapped_lambda(func, walked, items, work)
        elif func.type == "attribute" and _called_name(func) in SCANNERS:
            self.stack.append(self._new_loop(walked, MAPPED, walked))
            why = f".{_called_name(func)}() scans the sequence"
            self._hidden(func, why, func.child_by_field_name("object"))
            self.stack.pop()

    def _mapped_lambda(self, func, walked, items: list, work: list) -> None:
        """Visit the lambda's body inside a loop over the items; its parameters are the
        loop's variables, but for `repeat(ys)`: the same ys on every call."""
        params = func.child_by_field_name("parameters")
        names = [ts_text(p) for p in params.named_children] if params is not None else []
        pairs = list(zip(names, items, strict=False))
        self.item_names += [(name, _repeated(item) or item) for name, item in pairs]

        var = ", ".join(name for name, item in pairs if _repeated(item) is None)
        loop = self._new_loop(walked, MAPPED, walked, var)
        # the last pushed runs first: open the loop, the body, close it
        work += [self.stack.pop, func.child_by_field_name("body")]
        work.append(functools.partial(self.stack.append, loop))

    def _mapped_helper(self, helper: str, call, walked, items: list) -> None:
        target = self.graph.lookup(self.root, helper)
        if target is None:
            return
        loop = self._new_loop(walked, MAPPED, walked)
        if helper == self.short_name and not _is_method(self.root):
            self.recursive = True  # only the caveat: how often f runs is unknown
            return
        loops = [*self._repeated_loops(call), loop]
        self.helper_calls.append(HelperCall(helper, call, loops, target, items))

    def _recursion_names(self) -> dict[str, tuple[str, list]]:
        """Name -> (kind, binding nodes) for names always bound the same way: `xs` of
        `case [x, *xs]` is REST, `k` of `k = n - 1` is STEP."""
        # quadfix false positive: reports O(n^2), but the inner loop runs over the names one
        # node binds, each visited once: linear in the function.
        found: dict[str, tuple[str, list]] = {p: (CAPTURE, []) for p in self.params}
        for n in self._walk():
            for name, kind, node in _recursion_bindings(n):
                old, nodes = found.get(name, (kind, []))
                if old == CAPTURE and not nodes:
                    old = kind  # a parameter rebound: `n = n - 1`
                found[name] = (kind if kind == old else OTHER, [*nodes, node][-MAX_BINDINGS:])
        return found

    def _recursion_copies(self) -> None:
        """Lists copied once per level of a recursion that shrinks its input by a constant:
        n levels, each a pass over what is left or built so far."""
        # quadfix false positive: reports O(n^2), but each self-call's arguments are visited
        # once: linear in the function.
        names = self._recursion_names()
        tops: dict = {}
        sums: dict[int, list] = {}  # top node -> [node, self-calls in it, does one step]
        for call in self.self_calls:
            args = [_self_argument(a) for a in call.child_by_field_name("arguments").named_children]
            steps = self._argument_copies(args, names)
            top = _enclosing_sum(call, tops)
            entry = sums.setdefault(top.id, [top, 0, False])
            entry[1] += 1
            entry[2] |= steps
        for top, calls, steps in sums.values():
            # two calls branch (a tree walk, quicksort): the levels are not known to be n
            if steps and calls == 1 and top.type != "call" and _built_from(top):
                self._level_copy(top, GROWN_COPY_WHY)

    def _argument_copies(self, args: list, names: dict) -> bool:
        """Record the copies in one self-call's arguments; whether it steps by a constant."""
        bound = [names.get(ts_text(a), (OTHER, [])) for a in args]
        rests = [a for a in args if _is_rest_slice(a)]
        for a in args:
            if not _is_rest_slice(a) and self._is_scanned_rest(a):
                self._level_copy(a, REST_COPY_WHY)
        rests += [n for kind, nodes in bound if kind == REST for n in nodes]
        for node in rests:
            self._level_copy(node, REST_COPY_WHY)
        if not (rests or self._steps_by_constant(args, names)):
            return False
        for a in args:
            if _grows(a, names):
                self._level_copy(a, GROWN_COPY_WHY)
        return True

    def _is_scanned_rest(self, node) -> bool:
        """`s[j:]`, `s[j + 1:]` with `j` found by a search or moved step by step: the part
        cut off may be one item. Not `a[mid:]`, nor a size of unknown origin."""
        if (
            node.type != "subscript"
            or ts_text(node.child_by_field_name("value")) not in self.params
        ):
            return False
        part = node.child_by_field_name("subscript")
        if part.type != "slice" or len(part.named_children) != 1:
            return False
        if not ts_text(part).rstrip().endswith(":"):
            return False
        head, _sign = _sum_head(part.named_children[0])
        return head.type == "identifier" and self._is_scanned(ts_text(head))

    def _is_scanned(self, name: str) -> bool:
        """Whether every binding of `name` is a search, a step or a start, and one of them
        a search or a step."""
        # quadfix false positive: reports O(n^2), but each name's bindings are read once.
        bound = [
            (set(target_identifiers(n.child_by_field_name("left"))), n)
            for n in self._walk()
            if n.type in ("assignment", "augmented_assignment", "for_statement", "for_in_clause")
        ]
        found, open_, seen = False, [name], {name}
        while open_:
            current = open_.pop()
            origins = [_index_origin(n, current) for names, n in bound if current in names]
            if not origins or current in self.params or OTHER in origins:
                return False
            found |= STEP in origins
            fresh = set(origins) - seen - {STEP, START}
            seen |= fresh
            open_.extend(fresh)
        return found

    def _steps_by_constant(self, args: list, names: dict) -> bool:
        """`f(n - 1)`, or `f(a, i + 1)` with every other argument passed on as it came:
        `f(n // 2, d + 1)` and `f(node.next, d + 1)` only count their levels."""
        moves = [_constant_step(a) for a in args]
        if "-" in moves or any(names.get(ts_text(a), (OTHER,))[0] == STEP for a in args):
            return True
        return "+" in moves and all(
            move or _built_from(a) or self._unchanged(a, names)
            for a, move in zip(args, moves, strict=True)
        )

    def _unchanged(self, arg, names: dict) -> bool:
        """A parameter passed on as it came, or a literal."""
        name = ts_text(arg)
        return is_constant(arg) or (name in self.params and not names[name][1])

    def _find_branching(self) -> None:
        """A self-call that another one joins on the same level, or that a loop repeats:
        2^n calls and more when each moves on by a step. A repeated result counts as
        n^MIN_ENUMERATION."""
        if self.graph.is_free(self.root) or self._keeps_results() or self._consumes():
            return
        names = self._recursion_names()
        self.branching = self._stepping_branch(names)
        if self.branching is None:
            self.repeated = self._repeated_result(names)
        if self.branching is None and self.repeated is None:
            return
        outer = self.graph.enclosing_names(self.root) - self.graph.local_names(self.root)
        read = {ts_text(n) for n in self._walk() if n.type == "identifier"}
        sources = frozenset(self.params) | (read & outer)
        texts = [EXPONENTIAL + "n"] if self.branching is not None else ["n"] * MIN_ENUMERATION
        self.called.append(([], [Factor(t, sources) for t in texts]))

    def _stepping_branch(self, names: dict):
        """The second self-call of a level that moves on by a step, or a looped one."""
        # quadfix false positive: reports O(n^3), but the pairs are of at most MAX_BRANCHES calls.
        stepping, signs = [], defaultdict(set)
        for call in self.self_calls:
            steps = self._call_steps(call, names)
            for param, sign in steps.items():
                signs[param].add(sign)
            if steps:
                stepping.append(call)
        if any(len(found) > 1 for found in signs.values()):
            return None  # `i + 1` and `i - 1`: a walk over a grid, finite only if it marks cells

        looped = (c for c in stepping if c.id in self.looped_calls)
        pairs = itertools.combinations(stepping[:MAX_BRANCHES], 2)
        joined = (second for first, second in pairs if _both_run(first, second))
        return next(itertools.chain(looped, joined), None)

    def _repeated_result(self, names: dict):
        """A self-call written a second time on the same path, next to one on other data:
        `if f(t.left) > f(t.right): return f(t.left)`. A tree has n nodes, so two calls for
        some of them make more than n. `f(n // 2) * f(n // 2)` alone makes only n."""
        # quadfix false positive: reports O(n^3), but the pairs are of at most MAX_BRANCHES calls.
        calls = [c for c in self.self_calls[:MAX_BRANCHES] if self._same_each_time(c, names)]
        joined = [p for p in itertools.combinations(calls, 2) if _both_run(*p)]
        same = [p for p in joined if ts_text(p[0]) == ts_text(p[1])]
        others = {c.id for p in joined if ts_text(p[0]) != ts_text(p[1]) for c in p}
        others |= self.looped_calls  # `for c in t: ... f(c) ... f(c)`
        return next((b for a, b in same if a.id in others and b.id in others), None)

    def _same_each_time(self, call, names: dict) -> bool:
        """A self-call on a part of the input, through names bound at most once."""
        # quadfix false positive: reports O(n^2), but each argument's names are read once.
        args = [_self_argument(a) for a in call.child_by_field_name("arguments").named_children]
        read = {v for a in args for v in identifiers_in(a)}
        once = all(len(names[v][1]) <= 1 for v in read if v in names)
        return once and not all(self._unchanged(a, names) for a in args)

    def _consumes(self) -> bool:
        """`toks.pop()`, `next(it)`, `toks[pos]` with a nonlocal `pos`: a parser, where each
        call reads on. Not `path.pop()` after `path.append(x)`."""
        # quadfix false positive: reports O(n^2), but indices rarely nest, so each is read once.
        taken: set[str] = set()
        refilled: set[str] = set()
        shared: set[str] = set()
        indices: set[str] = set()
        for n in self._walk():
            if n.type in ("nonlocal_statement", "global_statement"):
                shared.update(ts_text(c) for c in n.named_children)
            elif n.type == "subscript":
                for sub in n.children_by_field_name("subscript"):
                    indices |= identifiers_in(sub)
            elif n.type == "call":
                func = n.child_by_field_name("function")
                if ts_text(func) == "next":
                    return True
                if func.type != "attribute":
                    continue
                method = ts_text(func.child_by_field_name("attribute"))
                owner = ts_text(func.child_by_field_name("object"))
                if method in CONSUMERS:
                    taken.add(owner)
                elif method in REFILLS:
                    refilled.add(owner)
        return bool(taken - refilled or shared & indices)

    def _branch_hints(self) -> list[str]:
        hints = [
            f"line {line_of(call)}: {hint.format(call=ts_text(call)[:60])}"
            for call, hint in ((self.branching, BRANCH_HINT), (self.repeated, REPEAT_HINT))
            if call is not None
        ]
        hints += [f"line {line}: {WALK_BACK_HINT.format(var=v)}" for line, v in self.walk_backs]
        return hints

    def _keeps_results(self) -> bool:
        """`memo[n] = ...`, `seen.add(n)`: calls may be answered from what is kept. Not
        `best[0] = ...`, nor `used.add(r)` undone by `used.remove(r)`."""
        added, undone = set(), set()
        for n in self._walk():
            if n.type in ("assignment", "augmented_assignment"):
                left = n.child_by_field_name("left")
                index = left.child_by_field_name("subscript") if left.type == "subscript" else None
                if index is not None and not is_constant(index):
                    return True
            elif n.type == "call" and n.child_by_field_name("function").type == "attribute":
                func = n.child_by_field_name("function")
                method = ts_text(func.child_by_field_name("attribute"))
                owner = ts_text(func.child_by_field_name("object"))
                if method in ("add", "update", "setdefault"):
                    added.add(owner)
                elif method in UNDO_METHODS:
                    undone.add(owner)
        return bool(added - undone)

    def _call_steps(self, call, names: dict) -> dict[str, str]:
        """Parameter -> "+" or "-" for those a self-call moves on by a step: {"i": "+"} for
        `f(a, i + 1)`. Empty when a parameter is replaced by a part of itself: `f(t.left,
        d + 1)`, `f(lo, mid)` walk a tree or halve, and the step only counts levels."""
        steps = {}
        for param, arg in _bound_arguments(self, call).items():
            if names.get(param, (CAPTURE,))[0] == OTHER:
                continue  # rebound: `sub, i = parse(i + 1)` moves on past what it read
            arg = _strip_parens(arg)
            head, sign = _sum_head(arg)
            name = ts_text(head)
            if name == param and sign:
                steps[param] = sign
            elif names.get(name, (OTHER,))[0] == STEP:  # k = n - 1
                steps[param] = "-"
            elif name == param or is_constant(arg) or _carries(arg, param):
                continue
            elif self._ranged_from(name, param):  # for j in range(i, n): f(j + 1)
                if sign:
                    steps[param] = sign
            elif param in self._parameters_of(arg):
                return {}
        return steps

    def _ranged_from(self, name: str, param: str) -> bool:
        """`name` is only the variable of a loop over `range(...)` that reads `param`."""
        nodes = self._bindings().get(name, [])
        if len(nodes) != 1 or nodes[0].type not in ("for_statement", "for_in_clause"):
            return False
        header = nodes[0].child_by_field_name("right")
        ranged = header.type == "call" and ts_text(header.child_by_field_name("function"))
        return ranged == "range" and param in identifiers_in(header)

    def _parameters_of(self, node) -> frozenset[str]:
        """The parameters an expression's value is made from."""
        origins = self.origins()
        return frozenset().union(*(origins.get(v, ()) for v in identifiers_in(node)))

    def _level_copy(self, node, why: str) -> None:
        key = (node.id, why)
        if key in self.level_copies:
            return
        self.level_copies.add(key)
        names = self._sources(node)
        self.hidden.append(
            dict(line=line_of(node), code=ts_text(node)[:60], why=why, loops=(), names=names)
        )
        self.called.append(([], [Factor("n", names)] * 2))

    # -- calls to functions of the module -----------------------------------
    def _sources(self, node) -> frozenset[str]:
        """The variables an expression's data comes from: `a[:i]` -> {a}, `rows[i]` ->
        {rows, i}, since the second is other data for every `i`."""
        # quadfix false positive: reports O(n*node), but slices do not nest in practice, so
        # the walks inside them cover the expression about once.
        inner = {c.id for n in own_walk(node) if n.type == "slice" for c in own_walk(n)}
        names = {ts_text(n) for n in own_walk(node) if n.id not in inner and is_variable(n)}
        return frozenset(names - PART_WRAPPERS - LINEAR_BUILTINS)

    def origins(self) -> dict[str, frozenset[str]]:
        """Local name -> the parameters and enclosing functions' variables its value is
        made from: `rows = sorted(a)` -> {"rows": {"a"}}."""
        # quadfix false positive: reports O(n^2), but each binding's names are visited once
        # and an origin set holds parameters only: linear in the function.
        if self._origins is not None:
            return self._origins
        outer = self.graph.enclosing_names(self.root)
        known = {p: frozenset([p]) for p in self.params}
        # storing into a parameter or an enclosing variable does not make it other data
        fixed = known.keys() | (outer - self.graph.local_names(self.root))
        found = dict(known)
        for n in self._walk():
            names, value = _data_flow(n)
            if value is not None and _is_fixed_size(value):
                continue
            for name in set(names) - fixed:
                made_of = [found.get(v, frozenset([v]) & outer) for v in self._sources(value)]
                found[name] = found.get(name, frozenset()).union(*made_of)
        for name, item in self.item_names:  # `sorted(a, key=lambda x: ...)`: x is from a
            if name not in fixed:
                made_of = [found.get(v, frozenset([v]) & outer) for v in self._sources(item)]
                found[name] = found.get(name, frozenset()).union(*made_of)
        self._origins = found
        return self._origins

    def _drawn_names(self) -> set[str]:
        """The locals set to a count that some call returned: `size = read_int(data)`."""
        # quadfix false positive: reports O(n^2), but an assignment binds each of its few
        # names once: linear in the function.
        if self._drawn is None:
            self._drawn = {
                name
                for n in self._walk()
                if n.type == "assignment"
                for names, value in [_data_flow(n)]
                if value is not None and value.type == "call" and _is_drawn(value)
                for name in names
            } - set(self.params)
        return self._drawn

    def _is_local(self, name: str) -> bool:
        if name in self.graph.enclosing_names(self.root):
            return True
        if any(name == n for n, _item in self.item_names):
            return True
        if self.root.type == "function_definition":
            return name in self.graph.local_names(self.root)
        return name in self.origins()

    def _from_arguments(self, names) -> frozenset[str]:
        """What of these names comes from outside this function."""
        origins, outer = self.origins(), self.graph.enclosing_names(self.root)
        return (names & outer - origins.keys()).union(*(origins.get(n, ()) for n in names))

    def caller_chains(self) -> list[tuple[Factor, ...]]:
        """This function's costs for its callers: each a product of sizes that come from
        its arguments. Not counted: constant ranges, module constants, and a
        non-counting `while`, often a short walk (union-find) and reported on its own."""
        # quadfix false positive: reports O(n^2), but each chain is one loop's enclosing
        # loops, at most the nesting depth (CPython allows at most 100 indentation levels).
        if self._chains is None:
            sizes = {l.index: self._loop_sizes(l) for l in self.loops}
            found = [
                [f for l in loops for f in sizes[l.index]] + self._sized(extra)
                for loops, extra in self.chains()
            ]
            found += [self._sized([Factor("n", p["names"])]) for p in self.passes]
            longest = sorted(
                {tuple(c[:MAX_POWER]) for c in found if c}, key=_cost_size, reverse=True
            )
            self._chains = longest[:MAX_CHAINS]
        return self._chains

    def _sized(self, factors: list[Factor]) -> list[Factor]:
        """The factors in terms of the arguments; those of nothing passed in are dropped."""
        traced = [Factor(f.text, self._from_arguments(f.sources), f.number) for f in factors]
        return [f for f in traced if f.sources]

    def _loop_sizes(self, loop: LoopInfo) -> list[Factor]:
        header = _loop_header(loop)
        if _counts_to_power(loop):
            return self._power_sizes(loop, header)
        if _is_fixed_size(header) or (loop.kind == "while" and loop.counting is None):
            return []
        stop = _range_stop(header)
        names = self._sources(stop if stop is not None else header)
        if stop is not None and (_is_drawn(stop) or names & self._drawn_names()):
            return []
        number = loop.kind == "while" or (stop is not None and "len(" not in ts_text(stop))
        return self._sized(
            [
                Factor(
                    f,
                    names & {f} or names,
                    number and not names & self.seq_params,
                )
                for f in loop.factors
            ]
        )

    def _power_sizes(self, loop: LoopInfo, condition) -> list[Factor]:
        names, mask = self._sources(condition), _submask_of(loop.node)
        if mask is not None:
            names |= self._sources(mask)  # `while True:` names nothing
        for limit in self._while_limits(loop.node):
            names |= self._sources(limit)
        number = not names & self.seq_params
        return self._sized([Factor(f, names & {f} or names, number) for f in loop.factors])

    def add_calls(self, cycle: set[int]) -> None:
        """Count the cost of each called function once per call; the callees are done.
        One of the same call cycle only adds its caveat: how often it runs is unknown."""
        # quadfix false positive: reports O(n^2), but a callee keeps at most MAX_CHAINS
        # costs of MAX_POWER factors: linear in the calls.
        for call in self.helper_calls:
            callee = self.graph.extractor(call.target)
            if callee.reaches_cycle:
                self.calls_recursive.append(call.name)
            if id(callee) in cycle:
                continue
            costs = [self._in_caller(callee, chain, call) for chain in callee.caller_chains()]
            cost = max(costs, key=_cost_size, default=[])
            if not cost or self.graph.is_free(call.target):
                continue
            loops = [f for l in call.loops if not l.amortized for f in l.factors]
            self.called.append((call.loops, cost))
            if not loops:
                self.inherited.append((_cost_size(cost), call.name))
            self._note_callee(callee, call, len(loops), _cost_size(cost))

    def _note_callee(self, callee: AIRExtractor, call: HelperCall, outer: int, cost: int) -> None:
        """Name the callee behind a cost: a caveat, and a hint when the product is made here."""
        nested = self.graph.is_nested(callee.root)
        what = f"the loops of nested `{call.name}`" if nested else f"the cost of `{call.name}`"
        if nested or outer or cost > 1:
            self.caveats.append(
                f"line {line_of(call.node)}: {what} (line {line_of(callee.root)}) "
                f"{'are' if nested else 'is'} counted per call"
            )
        if outer:
            code = ts_text(call.node)[:60]
            where = "inside a loop" if call.items is None else f"runs `{call.name}` once per item"
            fix = CALLEE_HINT.format(callee=f"`{call.name}`", at=line_of(callee.root))
            self.callee_hints.append(f"line {line_of(call.node)}: `{code}` {where}: {fix}")

    def _in_caller(self, callee: AIRExtractor, chain, call: HelperCall) -> list[Factor]:
        """A callee's cost in this function's names: `spin(k)` over `range(m)` -> [k]."""
        if call.items is None:
            bound = _bound_arguments(callee, call.node)
        else:
            bound, items = _bound_items(callee, call.items)
            kept = [f for f in chain if not f.sources & items]
            self.nested_parts |= len(kept) < len(chain)
            chain = kept
        placed = [self._factor_at(f, callee, bound, call.loops) for f in chain]
        return [f for f in placed if f is not None]

    def _factor_at(self, factor: Factor, callee, bound: dict, loops: list) -> Factor | None:
        """One factor at a call. None when its data is constant here, or differs from one
        iteration to the next: a part of the data the loop walks, paid once in all."""
        args = [bound[p] for p in sorted(factor.sources) if p in bound]
        args = [a for a in args if not _is_fixed_literal(a)]
        names = frozenset().union(*(self._sources(a) for a in args))
        names |= factor.sources - set(callee.params)  # a closure's variables
        if not any(self._is_local(n) for n in names):
            return None
        changing = names & self._changing(loops)
        fresh = any(FRESH_CALL_RE.search(ts_text(a)) for a in args)
        if (changing or fresh) and not (factor.number and self._counts_up(args, loops)):
            self.nested_parts = True
            return None
        return Factor(self._size_at(factor.text, callee, bound), names, factor.number)

    def _size_at(self, text: str, callee, bound: dict) -> str:
        """A callee's size by its name here: `k` or `2^k` of `spin(k)` called as `spin(m)`."""
        size = _size_of(text)
        if size not in callee.size_params:
            return text
        here = self._extent(bound[size]) if size in bound else "n"
        return text[: len(text) - len(size)] + here

    def _changing(self, loops: list) -> set[str]:
        """The names some of these loops binds again on every iteration."""
        # quadfix false positive: reports O(n^2), but each loop's body is walked once and
        # the result kept.
        for loop in loops:
            if loop.index not in self._varying:
                names = _loop_vars(loop)
                if loop.kind in ("for", "while"):
                    for n in own_walk(loop.node.child_by_field_name("body")):
                        names.update(_bound_names(n))
                self._varying[loop.index] = names
        return set().union(*(self._varying[l.index] for l in loops))

    @staticmethod
    def _counts_up(args: list, loops: list) -> bool:
        """`for i in range(n): spin(i)`: the argument is a counter, so it grows to n."""
        counters = {
            l.var for l in loops if l.kind != "while" and l.header.startswith(("range(", "count("))
        }
        return any(ts_text(a) in counters for a in args)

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
        # quadfix false positive: reports O(n^3) for loops x names x pushes, but `names` is the set
        # of identifiers in one while-condition that the body pops, which is tiny and bounded by
        # the source text, so the work is about O(loops * pushes of that name).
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
                # a refill (extend, +=, insert, a rebinding) is not a recorded
                # push: the pop count no longer bounds the iterations
                if c in _refilled(w.node.child_by_field_name("body")):
                    continue
                if pushes and all(w.index not in loops and loops <= ancestors for loops in pushes):
                    w.amortized = True
                    w.reason = (
                        f"line {w.line}: while over `{c}` pops `{c}` every "
                        f"iteration and `{c}` is pushed only outside it, so "
                        f"total iterations <= total pushes"
                    )
                    break

    def _swap_hints(self) -> list[str]:
        """XOR and temporary-variable swaps, and swap-based comparison sorts (bubble/selection/insertion)."""
        # quadfix false positive: reports O(n^2) for the block walk times the
        # statements, but swaps_in reads one block's direct statements once, so each
        # statement is visited once, and `base in compared` is a set lookup: linear.
        hints: list[str] = []
        # two loops that really cost a factor each (heap sifts amortize or use a heap)
        nested = not self.heap and any(
            sum(1 for c in l.chain() if not c.amortized) >= 2 for l in self.loops
        )
        # swap blocks and every array compared with an ordering operator, in one
        # walk: one membership test per candidate, not a body walk per candidate
        blocks, compared = _swap_scan(self.body)
        for block in blocks:
            for stmt, x, y, kind in swaps_in(block):
                line = line_of(stmt)
                # an XOR swap is wrong for aliases and non-ints whatever surrounds it
                if kind == SWAP_XOR:
                    hints.append(f"line {line}: " + XOR_HINT.format(x=x, y=y))
                if kind == SWAP_TEMP:
                    hints.append(f"line {line}: " + TEMP_HINT.format(x=x, y=y))
                base = _same_array(x, y)
                # compare-and-swap in a loop nest: the comparison sort the specs know
                if nested and base and base in compared:
                    hints.append(f"line {line}: " + SORT_HINT.format(base=base))
        return hints

    def _mask_hints(self) -> list[str]:
        """`x % (1 << y)` / `x % (2 ** y)` -> `x & ((1 << y) - 1)`."""
        return [
            f"line {line_of(node)}: " + MASK_HINT.format(x=x, m=m, y=y)
            for node, x, m, y in pow2_mods(self.body)
        ]

    def _pairwise_patterns(self) -> list[tuple[int, str]]:
        """(line, pattern) for pairwise i < j loop nests: pair_sum, pair_eq
        or pair_generic, from what the inner scan compares."""
        # quadfix false positive: reports O(n^2) for the header split inside the loop over loops,
        # but the split covers one loop header's variables, and the inner bodies read overlap only
        # through nesting, at most the nesting depth (CPython allows at most 100 indentation
        # levels): linear in the function.
        out = []
        for inner in self.loops:
            outer = inner.parent
            outer_var = _loop_var(outer)
            span = _range_view(inner)
            if span is None or not outer_var:
                continue
            first, nargs = span
            outer_vars = {v.strip() for v in outer_var.split(",")}
            if not (identifiers_in(first) & outer_vars) or nargs < 2:
                continue
            body = _scan_body(inner)
            if "==" in body and "+" in body:
                pattern = "pair_sum"
            elif "==" in body:
                pattern = "pair_eq"
            else:
                pattern = "pair_generic"
            out.append((outer.line, pattern))
        return out

    def _backward_scan_lines(self) -> list[int]:
        """Lines of non-amortized while loops that scan backwards for the
        nearest smaller/greater element."""
        # quadfix false positive: reports O(n^2), but each while walks its own condition and body
        # once, and those overlap only through nesting, at most the nesting depth (CPython allows at
        # most 100 indentation levels): linear in the function.
        lines = []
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
                lines.append(w.line)
        return lines

    def _pattern_tags(self) -> list[str]:
        """The canonical pattern tags of this function (mechanisms.py keys):
        what its hidden costs and loop shapes say, machine-readable."""
        tags = {p for p in (hidden_pattern(h) for h in self.hidden) if p is not None}
        tags.update(p for _line, p in self._pairwise_patterns())
        tags.update("counting_while" for l in self.loops if l.counting is not None)
        if self._backward_scan_lines():
            tags.add("backward_scan")
        if self.enumerations:
            tags.add("enumeration")
        return sorted(tags)

    def _hints(self) -> list[str]:
        # quadfix false positive: reports O(n^2) for the hidden costs times the
        # aggregates, but the aggregates are indexed by line and each hidden cost
        # does one dict lookup: linear in the hidden costs.
        hints = [
            f"line {l.line}: {COUNTING_NAME} over `{l.counting.var}` -> "
            f"`for {l.counting.var} in {l.counting.range_text()}`{l.counting.step_condition()}"
            for l in self.loops
            if l.counting is not None
        ]
        for line, pattern in self._pairwise_patterns():
            hints.append(
                f"line {line}: pairwise loops over i < j -> "
                f"{PAIRWISE_HINTS[pattern]}{pattern_evidence(pattern)}"
            )
        for line in self._backward_scan_lines():
            hints.append(
                f"line {line}: backward scan for the nearest "
                f"smaller/greater element -> a monotonic stack makes "
                f"it O(n) overall{pattern_evidence('backward_scan')}"
            )
        for line, call in self.enumerations:
            hints.append(
                f"line {line}: "
                + ENUMERATION_HINT.format(call=call)
                + pattern_evidence("enumeration")
            )
        seen_fixes: set = set()
        # aggregates indexed by line: one lookup per hidden cost, not a scan of all
        aggregates: dict[int, list[str]] = {}
        for h in self.hidden:
            if AGGREGATE_RE.match(h["code"]):
                aggregates.setdefault(h["line"], []).append(h["code"])
        for h in self.hidden:
            if "slice" in h["why"] and any(
                h["code"] in code for code in aggregates.get(h["line"], ())
            ):
                continue  # max(a[i:j]): one hint covers both
            pattern = hidden_pattern(h)
            where, fix = _place_and_fix(h["why"], pattern)
            key = (h["line"], fix)
            if key not in seen_fixes:
                seen_fixes.add(key)
                hints.append(
                    f"line {h['line']}: `{h['code']}` {where} -> {fix}{pattern_evidence(pattern)}"
                )
        hints.extend(self._branch_hints())
        hints.extend(self.callee_hints)
        hints.extend(self._swap_hints())
        hints.extend(self._mask_hints())
        return list(dict.fromkeys(hints))

    def chains(self) -> list[tuple[list[LoopInfo], list[Factor]]]:
        """(non-amortized loops, extra factors) of every cost: each loop nest, each
        hidden cost (one more pass) and each call counted by its own size."""
        # quadfix false positive: reports O(n^2) for the chains, but each is one loop's enclosing
        # loops, at most the nesting depth (CPython allows at most 100 indentation levels).
        costs: list[tuple[list[LoopInfo], list[Factor]]] = [
            (list(l.chain()), []) for l in self.loops
        ]
        costs += [
            ([self.loops[i] for i in h["loops"]], [Factor(self._pass_size(h), h["names"])])
            for h in self.hidden
        ]
        costs += self.called
        return [([l for l in loops if not l.amortized], extra) for loops, extra in costs]

    def _pass_size(self, hidden: dict) -> str:
        """What a hidden cost adds: a pass over n, or 2^k for a power tower of k levels."""
        if hidden["why"] != INT_TOWER_WHY:
            return "n"
        levels = self.loops[hidden["loops"][-1]].factors
        return EXPONENTIAL + next((f for f in levels if not _is_power_of(f)), "n")

    def scan(self) -> None:
        """Walk the code: loops, hidden costs, calls and amortization. The cost of the
        functions it calls comes later, from CallGraph.resolve."""
        nodes = enumerator_nodes(self.body)
        self.enumerators = {n.id: name for n, name in nodes}
        self.enumerations = [
            (line_of(n), ts_text(n.child_by_field_name("function"))) for n, _name in nodes
        ]
        if self.root.type == "function_definition":
            self.visit(self.body)
        else:
            for child in self.body.named_children:
                self.visit(child)
        if self.self_calls:
            self._recursion_copies()
            self._find_branching()
        self._amortize()

    def run(self) -> AIR:
        # quadfix false positive: reports O(n^2) for the chains over self.loops and self.hidden, but
        # each chain is one loop's enclosing loops, at most the nesting depth (CPython allows at
        # most 100 indentation levels): linear in the loops and hidden costs.
        self.graph.resolve(self)
        naive = max(
            ([f for l in loop.chain() for f in l.factors] for loop in self.loops),
            key=_cost_size,
            default=[],
        )
        real = max(
            (
                [f for l in loops for f in l.factors] + [f.text for f in extra]
                for loops, extra in self.chains()
            ),
            key=_cost_size,
            default=[],
        )
        containers = defaultdict(Counter)
        for name, op, _ in self.ops:
            containers[name][op] += 1
        uncertain = []
        if self.has_try:
            uncertain.append("try/except fallback path included in the bound")
        if self.heap:
            uncertain.append("heap operations cost O(log n) each")
        if any(_size_of(f) != "n" for l in self.loops for f in l.factors):
            uncertain.append("some loop extents are bounded by a non-sequence parameter")
        if any(
            l.kind == "while" and not l.amortized and not _counts_to_power(l) for l in self.loops
        ):
            uncertain.append(WHILE_CAVEAT)
        if self.nested_parts:
            uncertain.append(
                "n counts the total size of nested data: work on a part of a loop's "
                "variable is linear in the data walked, not a pass per iteration"
            )
        if any(h["why"] == INT_TOWER_WHY for h in self.hidden):
            uncertain.append(f"{INT_TOWER_CAVEAT}: the bound is {ENUMERATION_CAVEAT}")
        if self.branching is not None:
            uncertain.append(
                f"recursive: {BRANCH_CAVEAT}, about 2^n calls, {ENUMERATION_CAVEAT} when a loop "
                f"makes them"
            )
        elif self.repeated is not None:
            uncertain.append(
                f"recursive: {REPEAT_CAVEAT}: counted as n^{MIN_ENUMERATION}, more when the "
                f"recursion is deep"
            )
        elif self.recursive:
            copies = any(h["why"] in RECURSION_FIXES for h in self.hidden)
            counted = "only copies are counted, one per level; otherwise " if copies else ""
            uncertain.append(f"recursive: {counted}{RECURSION_CAVEAT}")
        uncertain += [
            f"calls recursive `{name}`: {RECURSION_CAVEAT}"
            for name in dict.fromkeys(self.calls_recursive)
        ]
        uncertain += [
            f"`{name}` enumerates a number of tuples with no fixed power of n: "
            f"counted as {count}, {ENUMERATION_CAVEAT}"
            for name, count in dict.fromkeys(self.enumerated)
        ]
        uncertain += dict.fromkeys(self.caveats)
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
            evidence=[l.reason for l in self.loops if l.amortized] + self.paid,
            hidden=[{k: h[k] for k in ("line", "code", "why")} for h in self.hidden],
            hints=self._hints(),
            uncertainties=uncertain,
            tags=self._pattern_tags(),
            inherited=self._inherited_from(_cost_size(real)),
        )

    def _inherited_from(self, degree: int) -> str | None:
        """The callee a quadratic bound comes from whole, None when a cost of this
        function reaches it too: the finding is then its own."""
        passed = [name for factors, name in self.inherited if factors == degree]
        own = sum(
            _cost_size(extra) + sum(_cost_size(l.factors) for l in loops) == degree
            for loops, extra in self.chains()
        )
        return passed[0] if degree > 1 and own == len(passed) else None


def _range_stop(header):
    """The argument of `range(...)` that sets how far it counts: `range(i + 1, n)` -> n,
    `range(n, 0, -1)` -> n; None for any other header."""
    if header.type != "call" or ts_text(header.child_by_field_name("function")) != "range":
        return None
    args = positional_args(header)
    sized = [a for a in args[:2] if not is_constant(a)]
    return sized[-1] if sized else None


def _is_drawn(limit) -> bool:
    """`rng.randint(1, 3)`, `read_int(data)`: a count some call returns, which says
    nothing about the size of its arguments."""
    calls = {
        ts_text(n.child_by_field_name("function")) for n in own_walk(limit) if n.type == "call"
    }
    return not calls <= SIZE_CALLS


def _data_flow(node):
    """(names, value) of a node that makes names from a value: `x = v`, `for x in v`,
    `x.append(v)`, `x[i] = v`."""
    if node.type == "call":
        func = node.child_by_field_name("function")
        fills = func.type == "attribute" and (
            ts_text(func.child_by_field_name("attribute")) in FILL_METHODS
        )
        root = part_root(func) if fills else None
        return [root] if root else (), node.child_by_field_name("arguments")
    if node.type in ("assignment", "augmented_assignment", "for_statement", "for_in_clause"):
        left, value = node.child_by_field_name("left"), node.child_by_field_name("right")
        stored = part_root(left) if left.type == "subscript" else None
        names = [stored] if stored else list(target_identifiers(left))
        return (names, value) if value is not None else ((), None)
    if node.type == "named_expression":
        return [ts_text(node.child_by_field_name("name"))], node.child_by_field_name("value")
    return (), None


def _is_fixed_literal(node) -> bool:
    """`(first, last)`, `[a, b]`: as long as it is written."""
    return node.type in ("tuple", "list") and not any(
        c.type == "list_splat" for c in node.named_children
    )


def _is_window(header) -> bool:
    """`a[-3:]`, `a[i:i + 3]`: a slice of fixed length."""
    part = header.child_by_field_name("subscript")
    if part is None or part.type != "slice":
        return False
    start, _, stop = ts_text(part).replace(" ", "").partition(":")
    width = stop.removeprefix(f"{start}+") if start else stop
    return slice_is_constant(part) or (width != stop and width.isdigit())


def _is_fixed_size(expr) -> bool:
    """A constant, a literal, a window `a[i:i + 3]`, or a comprehension over one."""
    if expr.type == "list_comprehension":
        clauses = [c for c in expr.named_children if c.type == "for_in_clause"]
        expr = clauses[0].child_by_field_name("right") if len(clauses) == 1 else expr
    return is_constant(expr) or _is_fixed_literal(expr) or _is_window(expr)


def _walked_names(call) -> set[str]:
    """The names a builtin call uses as sequences: `len(p)`, `enumerate(p)`, `map(f, p)`,
    `sorted(p, key=f)`."""
    name, args = ts_text(call.child_by_field_name("function")), positional_args(call)
    if name in ("len", "enumerate"):
        walked = args[:1]
    elif name in MAPPERS:
        walked = args[1:]
    else:
        walked = _called_per_item(call)[1]
    return {ts_text(a) for a in walked if a.type == "identifier"}


def _called_name(node) -> str:
    """`sort` of the call `xs.sort(...)` or the method `xs.sort`, `map` of `map(...)`."""
    func = node.child_by_field_name("function") if node.type == "call" else node
    return ts_text(func.child_by_field_name("attribute") if func.type == "attribute" else func)


def _called_per_item(call) -> tuple[Any, list]:
    """(function, iterables) of a call that runs the function once per item: `map(f, xs)`,
    `sorted(xs, key=f)`, `xs.sort(key=f)`; (None, []) for any other call."""
    func = call.child_by_field_name("function")
    if func.type == "attribute":
        if ts_text(func.child_by_field_name("attribute")) != "sort":
            return None, []
        items = [func.child_by_field_name("object")]
    else:
        name = ts_text(func)
        if name not in ITEM_CALLERS:  # most calls
            return None, []
        items = positional_args(call)
        if name in MAPPERS:
            return (items[0], items[1:]) if len(items) > 1 else (None, [])
        if len(items) != 1:  # max(a, b, key=f) compares the arguments written
            return None, []

    key = _keyword(call, "key")
    return (key, items) if key is not None else (None, [])


def _keyword(call, name: str):
    """The value of `name=value` in a call, or None."""
    for arg in call.child_by_field_name("arguments").named_children:
        if arg.type == "keyword_argument" and ts_text(arg.child_by_field_name("name")) == name:
            return arg.child_by_field_name("value")
    return None


def _loop_header(loop: LoopInfo):
    """What decides how often the loop runs: the iterable, or a `while` condition."""
    if loop.kind == MAPPED:
        return loop.node
    node: Any = loop.node
    return node.child_by_field_name("condition" if loop.kind == "while" else "right")


def _repeated(item):
    """ys of `repeat(ys)`, None for any other iterable."""
    if item.type != "call" or ts_text(item.child_by_field_name("function")) not in REPEATERS:
        return None
    return next(iter(positional_args(item)), None)


def _bound_items(callee, items: list) -> tuple[dict[str, object], set[str]]:
    """The arguments of `map(f, *items)`: (parameter -> a node that sizes it, parameters
    that get a new item per call). `range(n)` sizes its parameter by n, a counter."""
    found, fresh = {}, set()
    for name, item in zip(callee.params, items, strict=False):
        is_range = item.type == "call" and ts_text(item.child_by_field_name("function")) == "range"
        node = (_range_stop(item) or item) if is_range else _repeated(item)
        if node is None:
            fresh.add(name)
        else:
            found[name] = node
    return found, fresh


def _bound_arguments(callee, call) -> dict[str, object]:
    """Parameter -> argument node of a call. Left out: those that a `*args` hides, and
    a `*parts` parameter, whose length is the number of arguments written."""
    found = {}
    declared = [
        p
        for p in callee.root.child_by_field_name("parameters").named_children
        if p.type not in ("comment", "positional_separator")
    ]
    for param in declared:  # a nested function's defaults read its caller's variables
        default, name = param.child_by_field_name("value"), param.child_by_field_name("name")
        if default is not None and callee.graph.is_nested(callee.root):
            found[ts_text(name)] = default
    for param, name, arg in zip(declared, callee.params, positional_args(call), strict=False):
        if "splat" in param.type or "splat" in arg.type:
            break
        found[name] = arg
    for arg in call.child_by_field_name("arguments").named_children:
        if arg.type == "keyword_argument":
            found[ts_text(arg.child_by_field_name("name"))] = arg.child_by_field_name("value")
    return found


def _enclosing_functions(node):
    """The function definitions around a node, innermost first."""
    node = node.parent
    while node is not None:
        if node.type == "function_definition":
            yield node
        node = node.parent


def _definition_block(fn):
    """The node a definition stands in: its class, function or module body."""
    parent = fn.parent
    if parent is not None and parent.type == "decorated_definition":
        parent = parent.parent
    return parent


def _is_method(fn) -> bool:
    block = _definition_block(fn)
    return (
        block is not None and block.parent is not None and block.parent.type == "class_definition"
    )


def _scope_of(fn) -> tuple[dict[str, object], set[str]]:
    """(nested functions, names bound any other way) of one function."""
    functions: dict[str, object] = {}
    names = set(param_names(fn))
    work = [fn.child_by_field_name("body")]
    while work:
        node = work.pop()
        definition = node.child_by_field_name("definition") or node
        if definition.type == "function_definition":
            functions[ts_text(definition.child_by_field_name("name"))] = definition
        elif definition.type == "class_definition":
            names.add(ts_text(definition.child_by_field_name("name")))
        elif node.type != "lambda":
            names.update(_bound_names(node))
            work += reversed(node.named_children)
    return functions, names


def _module_functions(root) -> dict[str, object]:
    """Module-level function name -> definition, `if`/`try` blocks included; the last
    one in the source wins."""
    found = {}
    work = [root]
    while work:
        node = work.pop()
        node = node.child_by_field_name("definition") or node
        if node.type == "function_definition":
            found[ts_text(node.child_by_field_name("name"))] = node
        elif node.type in MODULE_BLOCKS:
            work += reversed(node.named_children)
    return found


# parents under which an identifier names a parameter, an import or an `as` target
NAMING_PARENTS = {
    "parameters",
    "lambda_parameters",
    "typed_parameter",
    "dotted_name",
    "aliased_import",
    "as_pattern_target",
    "list_splat_pattern",
    "dictionary_splat_pattern",
}
NAMED_PARENTS = {"default_parameter", "typed_default_parameter", "class_definition"}


def _rebinds_name(node) -> bool:
    """Whether an identifier gives its name another meaning: `def map`, `map = g`, an
    import, a parameter. A method `def map` does not."""
    parent = node.parent
    if parent.type == "function_definition":
        return is_field(node, "name") and not _is_method(parent)
    if parent.type in NAMED_PARENTS:
        return is_field(node, "name")

    # `with g() as (map, k)`: the target is around the tuple
    around = parent
    while around.type in PATTERN_TYPES and around.type not in NAMING_PARENTS:
        around = around.parent
    return around.type in NAMING_PARENTS or is_store(node)


class CallGraph:
    """The functions of one module and who calls whom, by name; methods, callbacks and
    imports are not followed.

    Functions that call each other in a cycle are taken as one group, which leaves a
    DAG of groups. It is walked callees first, so each function is analysed once and
    its cost is known when a caller needs it."""

    def __init__(self, node, skipped: Callable[[object], bool] | None = None):
        while node.parent is not None:
            node = node.parent
        self.module = node
        self.skipped = skipped  # a function whose cost its callers do not count
        self.names = frozenset(DEF_RE.findall(ts_text(node)))
        self._functions: dict[str, object] | None = None
        self._scopes: dict[int, tuple[dict[str, object], set[str]]] = {}
        self._enclosing: dict[int, frozenset[str]] = {}
        self._extractors: dict[int, AIRExtractor] = {}
        self._resolved: set[int] = set()
        self._free: dict[int, bool] = {}
        self._iterators: frozenset[str] | None = None

    # -- names ----------------------------------------------------------------
    def _scope(self, fn) -> tuple[dict[str, object], set[str]]:
        if fn.id not in self._scopes:
            self._scopes[fn.id] = _scope_of(fn)
        return self._scopes[fn.id]

    def lookup(self, fn, name: str):
        """The definition `name` means inside `fn`, None when it is not a function of
        this module or is bound to something else too."""
        if name not in self.names:
            return None
        scopes = [fn] if fn.type == "function_definition" else []
        for scope in (*scopes, *_enclosing_functions(fn)):
            functions, others = self._scope(scope)
            if name in others:
                return None
            if name in functions:
                return functions[name]
        if self._functions is None:
            self._functions = _module_functions(self.module)
        return self._functions.get(name)

    def iterators(self) -> frozenset[str]:
        """The PART_ITERATORS and CHEAP_FUNCTIONS that nothing in this module redefines;
        empty when it names no PART_ITERATORS."""
        if self._iterators is None:
            text = ts_text(self.module)
            # most modules name neither: skip the walk
            used = any(name in text for name in PART_ITERATORS)
            names = PART_ITERATORS | CHEAP_FUNCTIONS if used else frozenset()
            nodes = ts_walk(self.module) if used else ()
            self._iterators = names - {
                ts_text(n)
                for n in nodes
                if n.type == "identifier" and ts_text(n) in names and _rebinds_name(n)
            }
        return self._iterators

    def local_names(self, fn) -> set[str]:
        return self._scope(fn)[1] if fn.type == "function_definition" else set()

    def enclosing_names(self, fn) -> frozenset[str]:
        """The variables of the functions around `fn`."""
        if fn.id not in self._enclosing:
            scopes = [self._scope(f)[1] for f in _enclosing_functions(fn)]
            self._enclosing[fn.id] = frozenset().union(*scopes)
        return self._enclosing[fn.id]

    @staticmethod
    def is_nested(fn) -> bool:
        return next(_enclosing_functions(fn), None) is not None

    def is_free(self, fn) -> bool:
        """Decorated (a call may be cached) or skipped: callers count no cost."""
        if fn.id not in self._free:
            decorated = fn.parent is not None and fn.parent.type == "decorated_definition"
            self._free[fn.id] = decorated or (self.skipped is not None and self.skipped(fn))
        return self._free[fn.id]

    # -- costs, callees first -------------------------------------------------
    def extractor(self, fn) -> AIRExtractor:
        """The one extractor of a definition, scanned."""
        found = self._extractors.get(fn.id)
        if found is None:
            found = self._extractors[fn.id] = AIRExtractor(fn, graph=self)
            found.scan()
        return found

    def air(self, fn, name: str) -> AIR:
        extractor = self.extractor(fn)
        extractor.name = name
        return extractor.run()

    def resolve(self, extractor: AIRExtractor) -> None:
        """Count the callees' costs in `extractor` and in every function it reaches."""
        # quadfix false positive: reports O(n^2), but the groups split the functions: each
        # one's calls are walked once.
        root = extractor.root
        if root.id not in self._extractors:
            self._extractors[root.id] = extractor
            extractor.scan()
        if root.id in self._resolved:
            return
        for group in self._groups(root):
            members = [self._extractors[i] for i in group]
            cycle = len(group) > 1 or members[0].recursive
            for member in members:
                member.reaches_cycle = cycle or any(
                    self.extractor(c.target).reaches_cycle for c in member.helper_calls
                )
            ids = {id(m) for m in members}
            for member in members:
                member.add_calls(ids)
            self._resolved.update(group)

    def _groups(self, root):
        """Call cycles and single functions reached from `root`, callees before callers
        (Tarjan's strongly connected components, on an explicit stack)."""
        # quadfix false positive: reports O(n^2), but each call is followed once and each
        # function leaves `open_` once: linear in the calls.
        order: dict[int, int] = {}
        low: dict[int, int] = {}
        open_: list[int] = []
        is_open: set[int] = set()
        work = [(root.id, self._callees(root))]
        order[root.id] = low[root.id] = 0
        open_.append(root.id)
        is_open.add(root.id)
        while work:
            node, callees = work[-1]
            callee = next(callees, None)
            if callee is not None:
                if callee.id not in order:
                    order[callee.id] = low[callee.id] = len(order)
                    open_.append(callee.id)
                    is_open.add(callee.id)
                    work.append((callee.id, self._callees(callee)))
                elif callee.id in is_open:
                    low[node] = min(low[node], order[callee.id])
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[node])
            if low[node] == order[node]:
                group = [open_.pop()]
                while group[-1] != node:
                    group.append(open_.pop())
                is_open.difference_update(group)
                yield group

    def _callees(self, fn):
        targets = {c.target.id: c.target for c in self.extractor(fn).helper_calls}
        return iter([t for i, t in targets.items() if i not in self._resolved])


def extract_air(src: str) -> AIR:
    return AIRExtractor(ts_function(ts_parse(src))).run()


def fast_form_certificate(air: AIR) -> bool:
    """Amortized pop-guarded state over an auxiliary container, with no
    hidden-cost pattern. Used to skip dynamic work only; it must never
    suppress a static finding by itself. No reference implementation in the
    library carries it (pinned by a corpus test): only fast forms do."""
    return (
        any(l["amortized"] for l in air.loops)
        and (air.heap or any("push" in ops and "pop" in ops for ops in air.containers.values()))
        and not air.hidden
    )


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
    seen: set[str] = set()  # membership in a set, not a scan of the list

    def visit(n):
        if n.type == "identifier" and is_variable(n) and ts_text(n) in local:
            if ts_text(n) not in seen:
                seen.add(ts_text(n))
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
    # Canonicalize function definition names: their definition position uses
    # the None mapping, and their references must normalize the same way.
    for nm in _function_def_names(tree):
        mapping[nm] = "f"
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
    # quadfix false positive: reports O(n^2) for a slice copy inside the child loop, but the slices
    # are the disjoint gaps between siblings, so every source byte is copied at most once over the
    # whole recursion.
    if node.type == "identifier":
        name = ts_text(node)
        if (
            node.parent is not None
            and node.parent.type == "function_definition"
            and is_field(node, "name")
        ):
            # a def named in `rename` takes its own name (nested defs under mutate),
            # any other the function's new name (rename[None])
            out.append(rename.get(name, rename.get(None, name)))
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


def _function_def_names(tree) -> set[str]:
    """Return the set of identifiers that are the ``name`` field of a
    ``function_definition`` somewhere in the tree (i.e. every nested ``def``
    name plus the root function name)."""
    names: set[str] = set()
    for n in ts_walk(tree.root_node):
        if (
            n.type == "identifier"
            and n.parent is not None
            and n.parent.type == "function_definition"
            and is_field(n, "name")
        ):
            names.add(ts_text(n))
    return names


def mutate(src: str, rng: random.Random) -> str:
    """Consistent alpha-renaming of locals (and the function) plus random
    `x < y` <-> `y > x` flips. Sound for side-effect-free comparison operands."""
    # quadfix false positive: reports O(n^2) for the while loop under the for loop, but the while is
    # rejection sampling that retries only on a name collision in a space of len(WORDS) * 1000
    # names: O(1) expected per local.
    tree = ts_parse(src)
    fn = ts_function(tree)
    used: set[str] = set()
    mapping: dict = {}

    def fresh() -> str:
        while True:
            new = f"{rng.choice(WORDS)}_{rng.randrange(1000)}"
            if new not in used:
                used.add(new)
                return new

    for name in function_locals(fn):
        mapping[name] = fresh()
    mapping[None] = f"fn_{rng.randrange(10**6)}"
    # Each nested def gets its own new name, so calls like ``rec(...)`` follow
    # their definition; one sharing the root's name takes the root's new name.
    # Sorted: set order varies with PYTHONHASHSEED, and the rng must not.
    root = ts_text(fn.child_by_field_name("name"))
    for nm in sorted(_function_def_names(tree)):
        mapping[nm] = mapping[None] if nm == root else fresh()
    out = render(src.encode(), tree.root_node, mapping, lambda _n: rng.random() < 0.5)
    ts_parse(out)  # the rewrite must still parse cleanly
    return out
