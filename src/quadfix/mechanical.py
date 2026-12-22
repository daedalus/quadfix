"""Mechanical rewrites: source edits for patterns whose fix needs no problem
identification. `counting_while` -> the for-range form quadfix already hints,
a list used as a queue (`.pop(0)` / `.insert(0, ...)`) -> collections.deque, and,
behind an int guard, `expr in a` in a loop -> a set of a's items and `sum(a[:i])`
in a loop -> prefix sums.
All are behaviour-preserving by construction; analysis.py still verifies the
rewritten function against the original on the input model before applying.
"""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator
from dataclasses import dataclass, field
from enum import StrEnum
from itertools import accumulate
from typing import Any

from .air import (
    COMPREHENSIONS,
    DEF_TYPES,
    counting_while,
    is_field,
    is_store,
    own_walk,
    param_names,
    positional_args,
    target_identifiers,
    ts_text,
)


@dataclass
class MechanicalEdit:
    start: int  # byte range to replace
    end: int
    text: str
    line: int
    pattern: str  # reporting key: which mechanical family
    note: str  # human-readable, for the report row
    rep_src: str  # import marker consumed by _rewritten_source


# a statement that cannot be cut out cleanly becomes this no-op instead
NO_OP = "pass"


def _drop_statement(node, line: int, note: str) -> MechanicalEdit:
    """Remove a statement: its whole line when it is alone there, else `pass`
    in its place (`x = 1; i = 0` -> `x = 1; pass`), so no blank line is left
    and a body never empties."""
    prev, nxt = node.prev_named_sibling, node.next_named_sibling
    alone = (prev is None or prev.end_point[0] < node.start_point[0]) and (
        nxt is None or nxt.start_point[0] > node.end_point[0]
    )
    if alone and (prev is not None or nxt is not None):  # a statement stays in the block
        start = node.start_byte - node.start_point[1]  # the line's indentation
        return MechanicalEdit(start, node.end_byte + 1, "", line, "counting_while", note, "")
    return MechanicalEdit(node.start_byte, node.end_byte, NO_OP, line, "counting_while", note, "")


def _init_statement(start):
    """The `i = a` expression statement around the init value `a`."""
    return start.parent.parent


def _counting_edits(fn_node) -> list[MechanicalEdit]:
    """`i = a; while i < n: ...; i += 1` -> `for i in range(a, n)`: the
    header swap the hint prints, plus dropping the increment and the now dead
    init (the range evaluates `a`, once, as the init did). Only a literal
    positive step is mechanical: a variable step is only equivalent when
    positive, which is a fact about values, not syntax."""
    # quadfix false positive: reports O(n^2) for the walk x counting_while, but each
    # counting_while scans only its own while's subtree (the same call the AIR extractor
    # makes per while), so over the walk each node is reached a bounded number of times.
    edits = []
    for node in own_walk(fn_node):
        if node.type != "while_statement":
            continue
        counting = counting_while(node)
        if counting is None or not counting.step.isdigit():
            continue
        body = node.child_by_field_name("body")
        stmts = [c for c in body.named_children if c.type != "comment"]
        inc = stmts[-1]
        init = _init_statement(counting.start)
        colon = next(c for c in node.children if c.type == ":")
        # one note for the whole group: the report row shows the first edit's
        note = (
            f"counting `while` over `{counting.var}` -> "
            f"`for {counting.var} in {counting.range_text()}`"
        )
        edits.append(_drop_statement(init, init.start_point[0] + 1, note))
        # only the header up to its colon: the colon, any comment and the body's
        # own indentation (tabs too) stay as written
        edits.append(
            MechanicalEdit(
                node.start_byte,
                colon.start_byte,
                f"for {counting.var} in {counting.range_text()}",
                node.start_point[0] + 1,
                "counting_while",
                note,
                "",
            )
        )
        edits.append(_drop_statement(inc, inc.start_point[0] + 1, note))
    return edits


# methods that keep their meaning on a deque; pop()/append() at the back are
# identical, extend too. pop(0) and insert(0, ...) are the front-ops to rewrite.
QUEUE_KEEP_METHODS = {"append", "appendleft", "popleft", "extend", "pop"}


def _front_method(name: str) -> str | None:
    """The deque method that replaces `name(0, ...)`, or None."""
    return {"pop": "popleft", "insert": "appendleft"}.get(name)


def _queue_call_ok(node) -> bool:
    """Is this `q.method(...)` call queue-safe (or itself the front-op)?"""
    func = node.child_by_field_name("function")
    if func is None:
        return False
    name = ts_text(func.child_by_field_name("attribute"))
    if name in QUEUE_KEEP_METHODS and name != "pop":
        return True
    args = positional_args(node)
    if name == "pop" and not args:  # back-pop: identical on a deque
        return True
    return (
        _front_method(name) is not None
        and args
        and args[0].type == "integer"
        and ts_text(args[0]) == "0"
        and (name == "pop" or len(args) == 2)
    )


def _queue_use_ok(node) -> bool:
    """Is this identifier use of the container safe on a deque? Boolean
    contexts, len(), for-in iteration and the queue methods are; a subscript,
    a comparison or a call argument is not."""
    parent = node.parent
    if parent is None:
        return False
    if parent.type == "attribute" and is_field(node, "object"):
        if parent.parent is None or parent.parent.type != "call":
            return False
        return _queue_call_ok(parent.parent)
    if parent.type == "argument_list":
        call = parent.parent
        return (
            call is not None
            and call.type == "call"
            and ts_text(call.child_by_field_name("function")) == "len"
        )
    if parent.type == "for_statement":
        return is_field(node, "right")
    if parent.type in ("if_statement", "while_statement", "elif_clause"):
        return is_field(node, "condition")
    if parent.type in ("unary_operator", "boolean_operator", "parenthesized_expression"):
        return _queue_use_ok(parent)
    return False


def _empty_list_init(node) -> bool:
    """`[]` or `list()`: a container we could re-type to deque()."""
    return (
        node.type == "list"
        and not node.named_children
        or (
            node.type == "call"
            and ts_text(node.child_by_field_name("function")) == "list"
            and not positional_args(node)
        )
    )


def _record_assignment(node, inits: dict[str, Any], bad: set[str]) -> None:
    """`name = value`: an empty-list value is a queue init (a second one makes
    the name unusable); anything else bound to the name rules it out."""
    target = node.child_by_field_name("left")
    value = node.child_by_field_name("right")
    if target is None or target.type != "identifier":
        return
    name = ts_text(target)
    if value is not None and _empty_list_init(value):
        if name in inits:
            bad.add(name)  # two inits: no single switch site
        inits[name] = value
        return
    bad.add(name)  # bound to something else: not ours to re-type


def _queue_candidates(fn_node) -> tuple[dict[str, Any], set[str]]:
    """(empty-list inits, names unusable as queues): a container qualifies only
    when it has exactly one `[]`/`list()` init and every use is queue-safe."""
    inits: dict[str, Any] = {}
    bad: set[str] = set()
    for node in own_walk(fn_node):
        if node.type == "assignment":
            _record_assignment(node, inits, bad)
        elif node.type == "identifier" and not is_field(node, "left") and not _queue_use_ok(node):
            bad.add(ts_text(node))
        elif (
            node.type == "identifier"
            and is_store(node)
            and ts_text(node) in inits
            and node.parent is not None
            and node.parent.type not in ("assignment", "expression_statement")
        ):
            # `for q in a:` rebinds q (a plain assignment is the init, handled
            # above): it is no longer the queue
            bad.add(ts_text(node))
    return inits, bad


def _front_call_edit(node, name: str, method: str) -> MechanicalEdit:
    args = positional_args(node)
    value = ts_text(args[1]) if len(args) == 2 else None
    return MechanicalEdit(
        node.start_byte,
        node.end_byte,
        f"{name}.{method}({value or ''})",
        node.start_point[0] + 1,
        "queue_list",
        f"`{ts_text(node)}` -> `{name}.{method}(...)` on a deque",
        "from collections import deque\nq = deque()",
    )


def _queue_edits(fn_node) -> list[MechanicalEdit]:
    """A list used as a queue (`.pop(0)`, `.insert(0, x)`) -> deque: switch the
    one empty-list init, rewrite the front-ops. Fires only when every use of
    the container is queue-safe; anything else (subscripts, membership,
    passing it elsewhere) keeps the list."""
    inits, bad = _queue_candidates(fn_node)
    edits = []
    for node in own_walk(fn_node):
        if node.type != "call":
            continue
        func = node.child_by_field_name("function")
        if func is None or func.type != "attribute":
            continue
        obj = func.child_by_field_name("object")
        if obj is None or obj.type != "identifier":
            continue
        name = ts_text(obj)
        method = _front_method(ts_text(func.child_by_field_name("attribute")))
        # `s.pop()` is a back-pop, the same on a deque: only `pop(0)` moves
        args = positional_args(node)
        front = bool(args) and args[0].type == "integer" and ts_text(args[0]) == "0"
        if method is not None and front and name not in bad and name in inits:
            edits.append(_front_call_edit(node, name, method))
    switched: set[str] = set()
    for edit in edits[:]:  # one init switch per container, not per call site
        name = edit.text.split(".")[0]
        if name in switched:
            continue
        switched.add(name)
        init = inits[name]
        edits.append(
            MechanicalEdit(
                init.start_byte,
                init.end_byte,
                "deque()",
                init.start_point[0] + 1,
                "queue_list",
                f"`{name} = []` -> `{name} = deque()`",
                "from collections import deque\nq = deque()",
            )
        )
    return edits


# ---- `expr in a` in a loop -> a set, `sum(a[:i])` -> prefix sums --------------

LIST_MEMBERSHIP = "list_membership"
PREFIX_SUMS = "prefix_sums"
GUARDED_PATTERNS = {LIST_MEMBERSHIP, PREFIX_SUMS}  # they add work, so they must pay for it
SET_MIN = 16  # below it, building the set (or the sums) costs more than it saves
ACCUMULATE = "accumulate"
# import marker, and a runnable binding of the name
ACCUMULATE_SRC = "from itertools import accumulate\nsums = accumulate(())"
MAX_INDEX_CHAIN = 20  # names followed from a slice bound to the range() behind it
# calls that neither mutate an argument nor (without keywords) run user code
# (consume an iterable argument at once, so nothing of it outlives the call)
EAGER_BUILTINS = {"all", "any", "dict", "list", "max", "min", "set", "sorted", "sum", "tuple"}
PURE_BUILTINS = EAGER_BUILTINS | {
    "abs",
    "bool",
    "divmod",
    "enumerate",
    "int",
    "len",
    "range",
    "reversed",
    "str",
    "zip",
}
GUARD_BUILTINS = {"bool", "int", "len", "list", "map", "set", "type"}
MEMBERSHIP_BUILTINS = PURE_BUILTINS | GUARD_BUILTINS
FRESH_CALLS = {"dict", "list", "set", "sorted", "str", "tuple"}  # return a new object
FRESH_NODES = {
    "list",
    "dictionary",
    "set",
    "tuple",
    "string",
    "integer",
    "float",
    "true",
    "false",
    "none",
    "binary_operator",  # `[0] * n`, `b + [1]`: a new object
    "comparison_operator",
    "not_operator",
    "unary_operator",
} | (COMPREHENSIONS - {"generator_expression"})
INT_OPS = {"+", "-", "*", "//", "%"}  # int op int is an int (`/` and `**` may not be)
# `list += int` and `list -= int` raise; `list *= int` grows the list in place
SCALAR_AUGMENTS = {"+=", "-="}
# constructs that may run other code between two tests, or bind names unseen here
OPAQUE_NODES = {
    "as_pattern",
    "await",
    "delete_statement",
    "exec_statement",
    "future_import_statement",
    "global_statement",
    "import_from_statement",
    "import_statement",
    "keyword_argument",
    "match_statement",
    "named_expression",
    "nonlocal_statement",
    "with_statement",
    "yield",
} | DEF_TYPES
EARLY_EXITS = {"break_statement", "return_statement"}  # the set is built late, see SCAN_STEPS
STEP_SKIPS = {"continue_statement", "raise_statement"}
# a loop that may stop early scans the list for this many steps, then builds the
# set: stopping before costs a counter, stopping right after about 1.2x
SCAN_STEPS = 32
SIMPLE_STATEMENTS = {"expression_statement", "return_statement"}


class _Bound(StrEnum):
    """How a statement binds a name."""

    VALUE = "value"  # x = node
    AUGMENT = "augment"  # x += node, an int when both are
    ITEM = "item"  # for x in node
    INDEX = "index"  # for x in range(...), x of enumerate(...): always an int
    UNKNOWN = "unknown"


@dataclass
class _IntFacts:
    """What must hold at run time for a needle to be an int."""

    lists: set[str] = field(default_factory=set)  # parameters: lists of ints
    scalars: set[str] = field(default_factory=set)  # parameters: ints
    names: set[str] = field(default_factory=set)  # locals still to resolve

    def add(self, other: _IntFacts) -> bool:
        """Take over other's facts on parameters. Did that add any?"""
        before = len(self.lists) + len(self.scalars)
        self.lists |= other.lists
        self.scalars |= other.scalars
        return len(self.lists) + len(self.scalars) > before


class _MembershipScan:
    """The loops of a function whose tests or sums over a list parameter can
    read something built once.

    `for x in a: if x + 1 in a:` -> `_a_set = set(a) if <a is a list of
    ints, SET_MIN or longer> else a` before the loop, and `x + 1 in _a_set`.

    When the guard fails the name holds `a` itself, so floats, NaN, unhashable
    items and a set or dict argument run the original test. A loop that may
    `return` or `break` builds the set at step SCAN_STEPS instead.

    `sum(a[:i])` -> `(_a_sums[i] if _a_sums else sum(a[:i]))` in the same way,
    `_a_sums` being None when the guard fails: a running float sum rounds
    differently. Only for bounds within 0..len(a): `a[:-1]` counts from the end.

    Refused unless
    nothing in the function can mutate the list (through an alias neither) and
    the needle is an int whenever the guard holds: `[1] in a` is False where
    `[1] in set(a)` raises. Operators and iteration are assumed not to mutate
    their operands."""

    def __init__(self, fn_node):
        self.fn = fn_node
        self.params = set(param_names(fn_node))
        self.names: set[str] = set()
        self.tests: list[Any] = []
        self.sums: list[Any] = []  # `sum(a[...])` calls
        self.ranges: dict[tuple[str, str], tuple[int, int] | None] = {}  # _name_range's
        self.bindings: dict[str, list[tuple[_Bound, Any]]] = {}
        self.fresh: dict[str, bool] = {}  # _fresh's answers
        self.exits: dict[int, list | None] = {}  # exits_of's, by loop start
        self.first_break: dict[int, int] = {}  # loop start -> its first break
        self.text = fn_node.text  # one copy: Node.text copies on every read
        self.opaque = False
        # facts the mutation check relies on: `total += x` changes no list when
        # x is an int. Every guard states them, so a call where one is false
        # runs the original tests, whatever it mutates
        self.required = _IntFacts()
        self._collect()
        self.int_locals = self._resolve_ints() if self.tests or self.sums else {}

    def _collect(self) -> None:
        body = self.fn.child_by_field_name("body")
        stack = [body] if body is not None else []
        while stack:
            node = stack.pop()
            if self._is_opaque(node):
                self.opaque = True
                return
            if node.type == "identifier":
                self.names.add(ts_text(node))
            elif node.type == "comparison_operator" and self._is_test(node):
                self.tests.append(node)
            elif node.type == "call" and self._slice_of(node) is not None:
                self.sums.append(node)
            elif node.type in ("assignment", "augmented_assignment"):
                self._bind_assignment(node)
            elif node.type in ("for_statement", "for_in_clause"):
                self._bind_loop(node)
            stack.extend(reversed(node.children))

    def _is_opaque(self, node) -> bool:
        if node.type == "identifier":  # NFKC: two spellings can be one name
            return not ts_text(node).isascii()
        if node.type == "generator_expression":  # may run after the function returned
            return self._call(node.parent)[0] not in EAGER_BUILTINS
        return node.type in OPAQUE_NODES or node.type == "ERROR"

    def _is_test(self, node) -> bool:
        """`expr in a` / `expr not in a` with a parameter a, not a chain."""
        kids = node.children
        return (
            len(kids) == 3
            and kids[1].type in ("in", "not in")
            and kids[2].type == "identifier"
            and ts_text(kids[2]) in self.params
        )

    def _bind_assignment(self, node) -> None:
        # right is None for a bare annotation `x: int`
        right, kind = node.child_by_field_name("right"), _Bound.VALUE
        if node.type == "augmented_assignment":
            int_op = ts_text(node.child_by_field_name("operator"))[:-1] in INT_OPS
            kind = _Bound.AUGMENT if int_op else _Bound.UNKNOWN
        self._bind(node.child_by_field_name("left"), kind if right else _Bound.UNKNOWN, right)

    def _bind(self, target, kind: _Bound, node=None) -> None:
        single = target is not None and target.type == "identifier"
        for name in target_identifiers(target):
            bound = (kind, node) if single else (_Bound.UNKNOWN, None)
            self.bindings.setdefault(name, []).append(bound)

    def _bind_loop(self, node) -> None:
        """`for x in a`, `for i in range(...)`, `for i, x in enumerate(a)`."""
        left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
        callee, args = self._call(right)
        if callee == "range":
            return self._bind(left, _Bound.INDEX, right)
        if callee == "enumerate" and len(args) == 1 and len(left.named_children) == 2:
            index, item = left.named_children
            self._bind(index, _Bound.INDEX, right)
            return self._bind(item, _Bound.ITEM, args[0])
        return self._bind(left, _Bound.ITEM, right)

    @staticmethod
    def _call(node) -> tuple[str | None, list]:
        """(plain name called, positional arguments), or (None, [])."""
        if node is None or node.type != "call":
            return None, []
        func = node.child_by_field_name("function")
        return (ts_text(func) if func.type == "identifier" else None), positional_args(node)

    # -- can anything mutate the list? ----------------------------------------

    def _fresh(self, name: str) -> bool:
        """Is name only ever bound to objects made here? Such an object is
        never a parameter, so changing it cannot change the container."""
        if name not in self.fresh:
            bound = self.bindings.get(name, [])
            self.fresh[name] = (
                bool(bound)
                and name not in self.params
                and all(self._fresh_value(kind, node) for kind, node in bound)
            )
        return self.fresh[name]

    def _fresh_value(self, kind: _Bound, node) -> bool:
        if kind == _Bound.AUGMENT:  # `out += b` copies b's items into out
            return True
        return kind == _Bound.VALUE and (
            node.type in FRESH_NODES
            or self._call(node)[0] in FRESH_CALLS
            or self._require_int(node)
        )

    def _require_int(self, node) -> bool:
        """Is node an int under facts the guard can check? Records them."""
        facts = self.int_facts(node)
        if facts is None:
            return False
        self.required.add(facts)
        return True

    def _augment_safe(self, node) -> bool:
        left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
        if left.type == "identifier" and self._fresh(ts_text(left)):
            return True
        op = ts_text(node.child_by_field_name("operator"))
        return op in SCALAR_AUGMENTS and self._require_int(right)

    def _store_safe(self, node) -> bool:
        """`out[i] = v`: a store into a fresh container."""
        obj = node.child_by_field_name("value")
        return obj.type == "identifier" and self._fresh(ts_text(obj))

    def _attribute_safe(self, node) -> bool:
        """`out.append(x)`: a method called on a fresh container."""
        obj = node.child_by_field_name("object")
        called = node.parent.type == "call" and is_field(node, "function")
        return called and obj.type == "identifier" and self._fresh(ts_text(obj))

    def _node_safe(self, node) -> bool:
        if node.type == "attribute":
            return self._attribute_safe(node)
        if node.type == "call":
            func = node.child_by_field_name("function")
            return func.type == "attribute" or ts_text(func) in PURE_BUILTINS
        if node.type == "augmented_assignment":
            return self._augment_safe(node)
        if node.type == "subscript" and is_store(node):
            return self._store_safe(node)
        return True

    def immutable(self) -> bool:
        """No statement of the function can change a list it was passed."""
        if self.opaque or MEMBERSHIP_BUILTINS & (self.params | self.bindings.keys()):
            return False
        return all(self._node_safe(n) for n in own_walk(self.fn.child_by_field_name("body")))

    # -- is the needle an int? ------------------------------------------------

    def int_facts(self, node) -> _IntFacts | None:
        """The facts under which an expression is an int, or None."""
        facts = self._expression_facts(node)
        if facts is None:
            return None
        for name in facts.names:
            if name not in self.int_locals:
                return None
            facts.add(self.int_locals[name])
        return facts

    def _resolve_ints(self) -> dict[str, _IntFacts]:
        """The locals that hold only ints, each with its facts. `t = t + 1` is
        one when t's other bindings are: assume all, then drop those with a
        binding that is not, and every name that reads a dropped one."""
        # quadfix false positive: a worklist: each name is dropped once, and re-queued only
        # when its facts grow, at most once per parameter.
        table: dict[str, _IntFacts] = {}
        readers: dict[str, set[str]] = {}
        dropped: list[str] = []
        for name in self.bindings.keys() - self.params:
            facts = self._binding_facts(name)
            if facts is None:
                dropped.append(name)
                continue
            table[name] = facts
            for read in facts.names:
                readers.setdefault(read, set()).add(name)
        # a name read but never bound here is a global
        dropped += [read for read in readers if read not in self.bindings]

        while dropped:
            for name in readers.get(dropped.pop(), ()):
                if table.pop(name, None) is not None:
                    dropped.append(name)

        grown = list(table)
        while grown:
            name = grown.pop()
            for reader in readers.get(name, ()):
                if reader in table and table[reader].add(table[name]):
                    grown.append(reader)
        return table

    def _binding_facts(self, name: str) -> _IntFacts | None:
        facts = _IntFacts()
        for kind, node in self.bindings[name]:
            found: _IntFacts | None = None
            if kind == _Bound.INDEX:
                continue
            if kind == _Bound.ITEM and self._is_list_param(node):
                found = _IntFacts(lists={ts_text(node)})
            elif kind in (_Bound.VALUE, _Bound.AUGMENT):
                found = self._expression_facts(node)
            if found is None:
                return None
            facts.add(found)
            facts.names |= found.names
        return facts

    def _expression_facts(self, node) -> _IntFacts | None:
        """int_facts with the locals it reads left in `names`, unresolved."""
        facts, stack = _IntFacts(), [node]
        while stack:  # every operand must be an int; no recursion on long sums
            node = stack.pop()
            if node.type == "identifier":
                self._read_name(ts_text(node), facts)
                continue
            operands = self._int_operands(node, facts)
            if operands is None:
                return None
            stack += operands
        # a parameter that is also bound here has no single value to check
        return None if facts.scalars & self.bindings.keys() else facts

    def _read_name(self, name: str, facts: _IntFacts) -> None:
        (facts.scalars if name in self.params else facts.names).add(name)

    def _int_operands(self, node, facts: _IntFacts) -> list | None:
        """The parts of node that must be ints for it to be one, or None."""
        if node.type == "integer":
            return None if ts_text(node)[-1] in "jJ" else []
        if node.type == "parenthesized_expression":
            return [c for c in node.named_children if c.type != "comment"]
        if node.type == "unary_operator":
            return [node.child_by_field_name("argument")]
        if node.type == "binary_operator":
            if ts_text(node.child_by_field_name("operator")) not in INT_OPS:
                return None
            return [node.child_by_field_name("left"), node.child_by_field_name("right")]
        if node.type == "subscript":  # `a[i]` of a list of ints; a slice is no int
            obj = node.child_by_field_name("value")
            index = node.children_by_field_name("subscript")
            if len(index) != 1 or not self._is_list_param(obj):
                return None
            facts.lists.add(ts_text(obj))
            return index
        callee, args = self._call(node)
        return [] if callee == "len" and len(args) == 1 else None

    def _is_list_param(self, node) -> bool:
        """A parameter that is never rebound: its guard holds all along."""
        name = ts_text(node)
        return node.type == "identifier" and name in self.params and name not in self.bindings

    # -- does the loop pay for the set? ---------------------------------------

    def _driver(self, loop) -> str | None:
        """The parameter whose items the loop runs over, one step each."""
        clause = loop
        if loop.type in COMPREHENSIONS:
            clause = next(c for c in loop.named_children if c.type == "for_in_clause")
        right = clause.child_by_field_name("right")
        callee, args = self._call(right)
        if callee == "enumerate" and args:
            right = args[0]
        elif callee == "range":
            return self._ranged_list(args)
        if right is None or not self._is_list_param(right):
            return None
        return ts_text(right)

    def _ranged_list(self, args) -> str | None:
        """The list a range() counts through, give or take an item at each end:
        `range(len(a))`, `range(1, n)`, `range(len(a) - 1, -1, -1)`."""
        if not args or len(args) > 3:
            return None
        start, stop = (None, args[0]) if len(args) == 1 else args[:2]
        step = self._literal(args[2]) if len(args) == 3 else 1
        if step == -1:
            start, stop = stop, start
        elif step != 1:
            return None
        near = 0 if start is None else self._literal(start)
        root, shift = self._shifted(stop)
        name = self._length_of(root)
        return name if near in (-1, 0, 1) and shift in (-1, 0, 1) else None

    def _length_of(self, node) -> str | None:
        """a, for `len(a)` or a local only ever bound to it."""
        if node.type == "identifier":
            bound = self.bindings.get(ts_text(node), [])
            if ts_text(node) in self.params or len(bound) != 1 or bound[0][0] != _Bound.VALUE:
                return None
            node = bound[0][1]
        callee, args = self._call(node)
        known = callee == "len" and len(args) == 1 and self._is_list_param(args[0])
        return ts_text(args[0]) if known else None

    # -- does a slice stay inside the list? -----------------------------------

    def _slice_of(self, call) -> tuple[Any, Any, Any] | None:
        """(a, low, high) of `sum(a[low:high])`; a missing bound is None."""
        callee, args = self._call(call)
        if callee != "sum" or len(args) != 1 or args[0].type != "subscript":
            return None
        obj = args[0].child_by_field_name("value")
        index = args[0].children_by_field_name("subscript")
        if len(index) != 1 or index[0].type != "slice" or ts_text(obj) not in self.params:
            return None
        parts = [c for c in index[0].children if c.type != "comment"]
        colons = [i for i, c in enumerate(parts) if c.type == ":"]
        if len(colons) != 1 or len(parts) == 1:  # a step, or `a[:]`
            return None
        (at,) = colons
        return obj, parts[0] if at else None, parts[-1] if at < len(parts) - 1 else None

    @staticmethod
    def _literal(node) -> int | None:
        """The value of `3` or `-3`."""
        negative = node.type == "unary_operator" and ts_text(node.children[0]) == "-"
        digits = node.child_by_field_name("argument") if negative else node
        if digits.type != "integer":
            return None
        try:
            value = int(ts_text(digits), 0)
        except ValueError:  # `2j`
            return None
        return -value if negative else value

    def _shifted(self, node) -> tuple[Any, int]:
        """`(i + 1) - 3` as (i, -2): the expression under its literal offsets."""
        shift = 0
        while True:
            if node.type == "parenthesized_expression" and len(node.named_children) == 1:
                node = node.named_children[0]
                continue
            if node.type != "binary_operator":
                return node, shift
            left, right = node.child_by_field_name("left"), node.child_by_field_name("right")
            op = ts_text(node.child_by_field_name("operator"))
            if op == "+" and self._literal(left) is not None:
                left, right = right, left
            value = self._literal(right)
            if op not in ("+", "-") or value is None:
                return node, shift
            node, shift = left, shift + (value if op == "+" else -value)

    def _range_of(self, node, name: str, chain: int = 0) -> tuple[int, int] | None:
        """(low, high) with low <= value <= len(name) + high, or None. Holds
        when the guard does: the list then has SET_MIN items or more."""
        root, shift = self._shifted(node)
        value = self._literal(root)
        if value is not None:
            found: tuple[int, int] | None = (value, value - SET_MIN)
        elif root.type == "identifier":
            found = self._name_range(ts_text(root), name, chain + 1)
        else:
            found = (SET_MIN, 0) if self._length_of(root) == name else None
        return None if found is None else (found[0] + shift, found[1] + shift)

    def _name_range(self, local: str, name: str, chain: int) -> tuple[int, int] | None:
        """_range_of a local: it must hold for every binding."""
        key = (local, name)
        if key in self.ranges:
            return self.ranges[key]
        self.ranges[key] = None  # `i = i + 1` reads itself: no bound
        if local in self.params or chain > MAX_INDEX_CHAIN:
            return None
        found = []
        for kind, node in self.bindings.get(local, []):
            if kind == _Bound.INDEX:
                found.append(self._index_range(node, name, chain))
            elif kind == _Bound.VALUE:
                found.append(self._range_of(node, name, chain))
            else:
                return None
        known = [f for f in found if f is not None]
        if known and len(known) == len(found):
            self.ranges[key] = min(low for low, _ in known), max(high for _, high in known)
        return self.ranges[key]

    def _index_range(self, call, name: str, chain: int) -> tuple[int, int] | None:
        """_range_of the index of `range(...)` or `enumerate(a)`."""
        callee, args = self._call(call)
        if callee == "enumerate":
            return (0, -1) if ts_text(args[0]) == name else None
        if not args or len(args) > 3:
            return None
        found = [self._range_of(arg, name, chain) for arg in args[:2]]
        first, last = ((0, 0), found[0]) if len(args) == 1 else found
        step = self._literal(args[2]) if len(args) == 3 else 1
        if first is None or last is None or not step:
            return None
        return (first[0], last[1] - 1) if step > 0 else (last[0] + 1, first[1])

    def prefix_sum(self, call) -> tuple[str, str] | None:
        """(a, replacement) for a `sum(a[low:high])` inside the list, or None."""
        obj, low, high = self._slice_of(call) or (None, None, None)
        if obj is None or not self._is_list_param(obj):
            return None
        name = ts_text(obj)
        for bound in (low, high):
            found = (0, 0) if bound is None else self._range_of(bound, name)
            if found is None or found[0] < 0 or found[1] > 0:
                return None
        if self._fixed_width(low, high):
            return None

        sums, original = f"_{name}_sums", ts_text(call)
        if low is None:
            return name, f"({sums}[{ts_text(high)}] if {sums} else {original})"
        if high is None:
            return name, f"({sums}[-1] - {sums}[{ts_text(low)}] if {sums} else {original})"
        lo, hi = ts_text(low), ts_text(high)
        # an empty slice (low past high) sums to 0, not to a difference
        test = f"{sums} and ({lo}) <= ({hi})"
        return name, f"({sums}[{hi}] - {sums}[{lo}] if {test} else {original})"

    def _fixed_width(self, low, high) -> bool:
        """`a[:3]`, `a[i : i + 2]`: already O(1)."""
        if high is None:
            return False
        root, _shift = self._shifted(high)
        if low is None:
            return self._literal(root) is not None
        start, _shift = self._shifted(low)
        both = self._literal(root) is not None and self._literal(start) is not None
        return both or ts_text(root) == ts_text(start)

    def exits_of(self, loop) -> list | None:
        """The `return` and `break` statements in the loop, or None when it
        may stop or skip a test in a way no step counter can follow."""
        if loop.type == "generator_expression":  # `any(...)` stops at the first hit
            return [] if self._call(loop.parent)[0] == "sum" else None
        if loop.start_byte not in self.exits:
            jumps = [n for n in own_walk(loop) if n.type in EARLY_EXITS | STEP_SKIPS]
            skips = any(n.type in STEP_SKIPS for n in jumps)
            self.exits[loop.start_byte] = None if skips else jumps
            self._index_breaks(jumps)
        return self.exits[loop.start_byte]

    def _index_breaks(self, jumps) -> None:
        """Record where each loop is first broken."""
        # quadfix false positive: reports O(n^2) for the climb from each break to its loop, but
        # Python allows at most 20 nested blocks.
        for jump in jumps:  # in source order: the first one stays
            if jump.type != "break_statement":
                continue
            loop = jump.parent
            while loop.type not in ("for_statement", "while_statement"):
                loop = loop.parent
            self.first_break.setdefault(loop.start_byte, jump.start_byte)

    def _runs_each_step(self, loop, test) -> bool:
        """No step of the loop goes on without having run the test: a `break`
        ahead of it must leave the outermost loop, not one nested around it."""
        if self.exits_of(loop) is None:
            return False
        node = test.parent
        while node != loop:
            if self.first_break.get(node.start_byte, test.start_byte) < test.start_byte:
                return False
            node = node.parent
        return True

    def loop_of(self, test) -> tuple[Any, str] | None:
        """(outermost loop, its driver) when each of its steps runs the test."""
        # quadfix false positive: the walk up one test's ancestors, not a scan of the tree.
        loop, node = None, test
        while node.parent is not None and node.type != "block":
            parent = node.parent
            if not self._always_runs(node, parent):
                break
            if parent.type in COMPREHENSIONS:
                loop = parent
            node = parent
        while node.type == "block" and node.parent.type == "for_statement":
            if not is_field(node, "body"):
                return None
            loop = node = node.parent
            node = node.parent
        # the climb must end at the statement level, outside every loop
        if loop is None or self._inside_loop(loop) or not self._runs_each_step(loop, test):
            return None
        driver = self._driver(loop)
        return None if driver is None else (loop, driver)

    @staticmethod
    def _always_runs(node, parent) -> bool:
        """Does the parent expression or statement always evaluate this child?"""
        if parent.type == "boolean_operator":
            return is_field(node, "left")
        if parent.type == "conditional_expression":
            return node == parent.named_children[1]  # `x if <test> else y`
        if parent.type in COMPREHENSIONS:
            if node.type == "for_in_clause":  # an iterable: evaluated once
                return False
            clauses = [c for c in parent.named_children if c.type == "if_clause"]
            return node == clauses[0] if clauses else True
        if parent.type in ("if_statement", "while_statement"):
            return is_field(node, "condition")
        return parent.type != "elif_clause"

    @staticmethod
    def _inside_loop(node) -> bool:
        while node.parent is not None and node.parent.type not in DEF_TYPES:
            node = node.parent
            if node.type in COMPREHENSIONS or node.type in ("for_statement", "while_statement"):
                return True
        return False

    def anchor(self, loop) -> tuple[int, str] | None:
        """(byte offset, indentation) of the statement that holds the loop, or
        None when no line can go before it."""
        node, statement = loop, loop.type == "for_statement"
        while not statement and node.parent is not None:
            if not self._always_runs(node, node.parent):
                return None
            node = node.parent
            if node.type == "block":
                return None  # a compound statement's header
            statement = node.type in SIMPLE_STATEMENTS
        if node.parent is None or node.parent.type != "block":
            return None
        return self.line_start(node)

    def body_anchor(self, loop) -> tuple[int, str] | None:
        """anchor for the first statement of a `for` body."""
        body = loop.child_by_field_name("body")
        return self.line_start(next(c for c in body.named_children if c.type != "comment"))

    def line_start(self, node) -> tuple[int, str] | None:
        """(byte offset, indentation) of a statement that starts its line."""
        text, offset = self.text, node.start_byte - self.fn.start_byte
        line_start = text.rfind(b"\n", 0, offset) + 1
        indent = text[line_start:offset]
        if (
            line_start == 0
            or indent.strip()
            or text[max(0, line_start - 3) : line_start].rstrip(b"\r\n").endswith(b"\\")
        ):
            return None  # shares its line, or continues the one before
        return node.start_byte, indent.decode()


def _int_guard(container: str, driver: str, facts: _IntFacts, steps: int) -> str:
    """The run-time condition of a rewrite: cheap checks first, item scans last.
    The driver must hold `steps` items: fewer do not repay the set."""
    # dict.fromkeys: ordered, and the driver is often the container itself
    long = dict.fromkeys((container, driver))
    lists = dict.fromkeys((*long, *sorted(facts.lists)))
    checks = [f"type({p}) is list" for p in lists]
    checks += [f"len({p}) >= {steps if p == driver else SET_MIN}" for p in long]
    checks += [f"type({p}) in (int, bool)" for p in sorted(facts.scalars)]
    # map() runs in C, about twice as fast as `all(... for ...)`
    items = dict.fromkeys((container, *sorted(facts.lists)))
    checks += [f"{{int, bool}}.issuperset(map(type, {p}))" for p in items]
    return " and ".join(checks)


def _set_binding(name: str, driver: str, facts: _IntFacts, steps: int) -> str:
    """`_a_set = set(a) if <guard> else a`."""
    return f"_{name}_set = set({name}) if {_int_guard(name, driver, facts, steps)} else {name}"


def _late_binding(scan, loop, name: str, driver: str, facts: _IntFacts) -> list[tuple[int, str]]:
    """(offset, text) insertions that build the set at step SCAN_STEPS:

    _a_set, _a_steps = a, 0
    for x in a:
        _a_steps += 1
        if _a_steps == 32:
            _a_set = set(a) if <guard> else a
    """
    before, inside = scan.anchor(loop), scan.body_anchor(loop)
    if before is None or inside is None:
        return []
    (pos, indent), (body_pos, body_indent) = before, inside
    steps, set_name = f"_{name}_steps", f"_{name}_set"
    deeper = body_indent + ("\t" if body_indent.endswith("\t") else "    ")
    lines = [
        f"{steps} += 1",
        f"{body_indent}if {steps} == {SCAN_STEPS}:",
        f"{deeper}{_set_binding(name, driver, facts, 2 * SCAN_STEPS)}",
        body_indent,
    ]
    return [(pos, f"{set_name}, {steps} = {name}, 0\n{indent}"), (body_pos, "\n".join(lines))]


def _early_binding(scan, loop, name: str, driver: str, facts: _IntFacts) -> list[tuple[int, str]]:
    """The (offset, text) insertion that builds the set before the loop."""
    anchor = scan.anchor(loop)
    if anchor is None:
        return []
    pos, indent = anchor
    return [(pos, f"{_set_binding(name, driver, facts, SET_MIN)}\n{indent}")]


def _membership_edits(scan) -> Iterator[list[MechanicalEdit]]:
    """One edit group per (loop, container): the set before the loop, and the
    tests that read it."""
    # quadfix false positive: reports O(n^2) for groups x uses, but each use is in one group.
    groups: dict[tuple[int, str], tuple[Any, str, _IntFacts, list]] = {}
    for test in scan.tests:
        needle, _op, container = test.children
        name = ts_text(container)
        found = scan.loop_of(test)
        facts = scan.int_facts(needle)
        if found is None or facts is None or name in scan.bindings:
            continue
        loop, driver = found
        group = groups.setdefault((loop.start_byte, name), (loop, driver, _IntFacts(), []))
        group[2].add(facts)
        group[2].add(scan.required)
        group[3].append(container)

    for (_start, name), (loop, driver, facts, uses) in groups.items():
        if {f"_{name}_set", f"_{name}_steps"} & (scan.names | scan.params):
            continue
        if facts.scalars & (facts.lists | {name, driver}):
            continue  # no argument is both a list and an int: the guard never holds
        bind = _late_binding if scan.exits_of(loop) else _early_binding
        bindings = bind(scan, loop, name, driver, facts)
        if not bindings:
            continue
        set_name = f"_{name}_set"
        line = uses[0].start_point[0] + 1
        note = f"membership tests on `{name}` in a loop -> a set of its items, int-guarded"
        yield [
            *(
                MechanicalEdit(pos, pos, text, line, LIST_MEMBERSHIP, note, "")
                for pos, text in bindings
            ),
            *(
                MechanicalEdit(
                    use.start_byte,
                    use.end_byte,
                    set_name,
                    use.start_point[0] + 1,
                    LIST_MEMBERSHIP,
                    note,
                    "",
                )
                for use in uses
            ),
        ]


def _prefix_sum_edits(scan) -> Iterator[list[MechanicalEdit]]:
    """One edit group per (loop, list): the prefix sums before the loop, and the
    `sum(a[...])` calls that read them."""
    # quadfix false positive: reports O(n^2) for groups x uses, but each use is in one group.
    if ACCUMULATE in scan.names | scan.params:
        return
    groups: dict[tuple[int, str], tuple[Any, str, list]] = {}
    for call in scan.sums:
        found, replaced = scan.loop_of(call), scan.prefix_sum(call)
        # a loop that stops early summed short slices only: nothing to repay
        # the pass over the whole list with
        if found is None or replaced is None or scan.exits_of(found[0]):
            continue
        name, text = replaced
        loop, driver = found
        groups.setdefault((loop.start_byte, name), (loop, driver, []))[2].append((call, text))

    for (_start, name), (loop, driver, uses) in groups.items():
        anchor, facts = scan.anchor(loop), scan.required
        if anchor is None or f"_{name}_sums" in scan.names | scan.params:
            continue
        if facts.scalars & (facts.lists | {name, driver}):
            continue  # no argument is both a list and an int: the guard never holds
        pos, indent = anchor
        guard = _int_guard(name, driver, facts, SET_MIN)
        sums = f"list(accumulate({name}, initial=0))"
        binding = f"_{name}_sums = {sums} if {guard} else None\n{indent}"
        note = f"`sum({name}[...])` in a loop -> prefix sums, int-guarded"
        spans = [(pos, pos, binding, uses[0][0])]
        spans += [(call.start_byte, call.end_byte, text, call) for call, text in uses]
        yield [
            MechanicalEdit(
                start, end, text, at.start_point[0] + 1, PREFIX_SUMS, note, ACCUMULATE_SRC
            )
            for start, end, text, at in spans
        ]


def _guarded_edits(fn_node) -> Iterator[list[MechanicalEdit]]:
    if fn_node.type != "function_definition":  # module-level code has no parameters
        return
    scan = _MembershipScan(fn_node)
    if (scan.tests or scan.sums) and scan.immutable():
        yield from _membership_edits(scan)
        yield from _prefix_sum_edits(scan)


def span_index(spans: list[tuple[int, int]]) -> tuple[list[int], list[int]]:
    """(sorted starts, furthest end up to each): touches_span's lookup table."""
    ordered = sorted(spans)
    return [start for start, _ in ordered], list(accumulate((end for _, end in ordered), max))


def touches_span(group: list[MechanicalEdit], index: tuple[list[int], list[int]]) -> bool:
    """Does an edit of the group touch bytes that an indexed span replaces?"""
    starts, reach = index
    for e in group:
        before = bisect_left(starts, max(e.end, e.start + 1))  # spans starting ahead of e's end
        if before and reach[before - 1] > e.start:
            return True
    return False


def edits_overlap(group: list[MechanicalEdit], spans: list[tuple[int, int]]) -> bool:
    """touches_span for one group: no table to keep."""
    return touches_span(group, span_index(spans))


def mechanical_edits(fn_node) -> list[MechanicalEdit]:
    """All mechanical pattern edits for one function, in source order."""
    edits = _counting_edits(fn_node) + _queue_edits(fn_node)
    index = span_index([(e.start, e.end) for e in edits])
    for group in _guarded_edits(fn_node):
        # `q.insert(0, x in a)` is replaced whole by the queue edit. The guarded
        # groups never overlap each other: a slice bound they accept holds no test
        if not touches_span(group, index):
            edits += group
    return sorted(edits, key=lambda e: e.start)
