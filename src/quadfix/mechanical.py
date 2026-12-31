"""Mechanical rewrites: source edits for patterns whose fix needs no problem
identification. `counting_while` -> the for-range form quadfix already hints,
a list used as a queue (`.pop(0)` / `.insert(0, ...)`) -> collections.deque, and,
behind an int guard, `expr in a` in a loop -> a set of a's items and `sum(a[:i])`
in a loop -> prefix sums, windows `sum(a[i : i + k])` included.
All are behaviour-preserving by construction; analysis.py still verifies the
rewritten function against the original on the input model before applying.
"""

from __future__ import annotations

import itertools
from bisect import bisect_left
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field, replace
from enum import StrEnum
from itertools import accumulate
from typing import Any, NamedTuple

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
    # `i += 1 ;`: cutting the statement would leave `;` alone on the line
    alone = alone and (node.next_sibling is None or node.next_sibling.type != ";")
    if alone and (prev is not None or nxt is not None):  # a statement stays in the block
        # from the line break before it: the file may end without one after it
        start = node.start_byte - node.start_point[1] - 1
        return MechanicalEdit(start, node.end_byte, "", line, "counting_while", note, "")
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
GROWING_MEMBERSHIP = "growing_membership"
GUARDED_PATTERNS = {
    LIST_MEMBERSHIP,
    PREFIX_SUMS,
    GROWING_MEMBERSHIP,
}  # they add work, so they must pay for it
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
STARRED = {"list_splat", "list_splat_pattern"}
FLOOR_OPS = {"//", ">>"}  # by a positive literal: a window's half width
MAX_DIVISOR = 8  # bounds that mix k and k // 8 are checked once per remainder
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


class _PastEnd(StrEnum):
    """What a window that may end past len(a) becomes."""

    REFUSED = "refused"
    CUT = "cut"  # `min(i + k, len(a))`, as the slice does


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


_Slice = tuple[Any, Any, Any]  # (a, low, high) of `a[low:high]`, None for no bound
# c + d * k, for the width k of a window: (c, d)
_Form = tuple[int, int]


@dataclass(frozen=True)
class _Width:
    """What index bounds may count in, k in `a[i : i + k]`, and what holds for
    it: k >= least and len(a) >= spent * k + room. The name is a loop index, a
    parameter, or an expression in that parameter such as `k // 2`."""

    name: str
    least: int
    spent: int = 0
    room: int = SET_MIN
    param: str = ""  # the guard checks it; a loop index has none
    # the name is `param // divisor`, for a param that leaves this remainder:
    # then param itself, and `(param + c) // divisor`, are exact in the width
    divisor: int = 0
    rest: int = 0

    def length(self, slope: int) -> _Form:
        """The least len(a), to set against a form of that slope."""
        return (self.room, self.spent) if slope else (SET_MIN, 0)

    def lowest(self, form: _Form) -> int:
        return form[0] + form[1] * self.least

    def holds(self, form: _Form) -> bool:
        """Is c + d * k >= 0 for every k?"""
        return form[1] >= 0 and self.lowest(form) >= 0

    def loosest(self, forms: list[_Form], pick: Callable) -> _Form:
        """One form below (pick=min) or above (pick=max) all of them."""
        slope = pick(d for _c, d in forms)
        return pick(map(self.lowest, forms)) - slope * self.least, slope


class _Floored(NamedTuple):
    """`(k + 1) // 2`: its text, k, 1 and 2."""

    text: str
    param: str
    offset: int
    divisor: int


def _remainders(param: str, divisor: int) -> list[_Width]:
    """The width `param // divisor`, once per remainder."""
    name = f"{param} // {divisor}"
    return [
        _Width(name, SET_MIN, param=param, divisor=divisor, rest=rest) for rest in range(divisor)
    ]


NO_WIDTH = _Width("", 0)  # matches no name: every form is a constant


def _negated(form: _Form) -> _Form:
    return -form[0], -form[1]


def _shift(form: _Form, by: _Form) -> _Form:
    return form[0] + by[0], form[1] + by[1]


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
    In a window `a[i : i + k]` the bounds are known in terms of k (_Width).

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
        self.sums: list[tuple[Any, _Slice]] = []  # `sum(a[...])` calls
        self.ranges: dict[tuple[str, str, _Width], tuple[_Form, _Form] | None] = {}  # _name_range's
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
            elif node.type == "call" and (part := self._slice_of(node)) is not None:
                self.sums.append((node, part))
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
        left = node.child_by_field_name("left")
        if right is not None and (left.type, right.type) == ("pattern_list", "expression_list"):
            targets, values = left.named_children, right.named_children
            if len(targets) == len(values) and not STARRED & {c.type for c in (*targets, *values)}:
                for target, value in zip(targets, values, strict=True):  # `lo, hi = i - k, i + k`
                    self._bind(target, kind, value)
                return
        self._bind(left, kind if right else _Bound.UNKNOWN, right)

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

    def _driver(self, loop, width: _Width = NO_WIDTH) -> tuple[str, int] | None:
        """(the parameter whose items the loop runs over, one step each, and
        how many times the width is taken off its steps)."""
        clause = loop
        if loop.type in COMPREHENSIONS:
            clause = next(c for c in loop.named_children if c.type == "for_in_clause")
        right = clause.child_by_field_name("right")
        callee, args = self._call(right)
        if callee == "enumerate" and args:
            right = args[0]
        elif callee == "range":
            return self._ranged_list(args, width)
        if right is None or not self._is_list_param(right):
            return None
        return ts_text(right), 0

    def _ranged_list(self, args, width: _Width) -> tuple[str, int] | None:
        """_driver of a range() that counts through a list, give or take an item
        at each end: `range(len(a))`, `range(1, n)`, `range(len(a) - 1, -1, -1)`,
        and for a window `range(len(a) - k + 1)`."""
        if not args or len(args) > 3:
            return None
        start, stop = (None, args[0]) if len(args) == 1 else args[:2]
        step = self._literal(args[2]) if len(args) == 3 else 1
        if step == -1:
            start, stop = stop, start
        elif step != 1:
            return None
        near = (None, (0, 0)) if start is None else self._linear(start, width)
        far = self._linear(stop, width)
        if near is None or far is None or near[0] is not None or far[0] is None:
            return None
        name, spent = self._length_of(far[0]), near[1][1] - far[1][1]
        ends = max(abs(near[1][0]), abs(far[1][0]))
        if name is None or spent < 0 or ends > max(1, width.divisor):
            return None
        return name, spent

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

    def _slice_of(self, call) -> _Slice | None:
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

    def _linear(self, node, width: _Width = NO_WIDTH) -> tuple[Any, _Form] | None:
        """`(i + 1) - (k - 3)` as (i, (4, -1)): the one term that is neither a
        literal nor the width (None without one), and the sum of the others."""
        root, form = None, (0, 0)
        stack = [(node, 1)]
        while stack:  # no recursion on long sums
            node, sign = stack.pop()
            value = self._literal(node)
            if value is not None:
                form = _shift(form, (sign * value, 0))
            elif node.type == "parenthesized_expression" and len(node.named_children) == 1:
                stack.append((node.named_children[0], sign))
            elif node.type == "binary_operator" and node.children[1].type in ("+", "-"):
                right = node.child_by_field_name("right")
                stack.append((right, sign if node.children[1].type == "+" else -sign))
                stack.append((node.child_by_field_name("left"), sign))
            elif (term := self._width_form(node, width)) is not None:
                form = _shift(form, term if sign == 1 else _negated(term))
            elif root is None and sign == 1:
                root = node
            else:
                return None
        return root, form

    def _width_form(self, node, width: _Width) -> _Form | None:
        """What a term is worth in the width: k is (0, 1), and where the width is
        k // 2 and k is odd, k is (1, 2) and (k + 1) // 2 is (1, 1)."""
        text = ts_text(node) if node.type == "identifier" else ""
        if text and text == width.name:
            return (0, 1) if width.param or self._loops_over(node) else None
        if not width.param or width.param == width.name:
            return None
        if width.divisor and text == width.param:
            return width.rest, width.divisor
        found = self._floored(node)
        if found is None:
            return None
        if width.divisor and (found.param, found.divisor) == (width.param, width.divisor):
            return (width.rest + found.offset) // width.divisor, 1
        return (0, 1) if found.text == width.name else None

    def _floored(self, node) -> _Floored | None:
        """`k // 2`, `(k + 1) // 2`, `k >> 1`, or a local only ever bound to one:
        with k a parameter, it never changes."""
        node = self._bound_value(node)
        op = node.children[1].type if node.type == "binary_operator" else None
        by = self._literal(node.child_by_field_name("right")) if op in FLOOR_OPS else None
        if by is None or by < 1:
            return None
        root, (offset, _slope) = self._linear(node.child_by_field_name("left")) or (None, (0, 0))
        param = "" if root is None else ts_text(root)
        if param not in self.params or param in self.bindings:
            return None
        base = f"({param} {'-' if offset < 0 else '+'} {abs(offset)})" if offset else param
        divisor = by if op == "//" else 1 << min(by, MAX_DIVISOR)
        return _Floored(f"{base} {op} {by}", param, offset, divisor)

    def _bound_value(self, node) -> Any:
        """The value of a local bound once, without its parentheses, or the node."""
        value = self._only_value(node)
        node = node if value is None else value
        while node.type == "parenthesized_expression" and len(node.named_children) == 1:
            node = node.named_children[0]
        return node

    def _only_value(self, node) -> Any:
        """The value of a local with a single binding, an assignment, or None."""
        name = ts_text(node) if node.type == "identifier" else ""
        bound = self.bindings.get(name, [])
        single = len(bound) == 1 and bound[0][0] == _Bound.VALUE and name not in self.params
        return bound[0][1] if single else None

    def _just_bound(self, reader) -> Any:
        """_only_value when it was assigned earlier in a block around this read:
        on this step of every loop around the assignment, not on a past one."""
        value = statement = self._only_value(reader)
        while statement is not None and statement.type != "expression_statement":
            statement = statement.parent
        if statement is None or statement.parent.type != "block":
            return None
        after = statement.end_byte <= reader.start_byte < statement.parent.end_byte
        return value if after else None

    def _in_place(self, node) -> Any:
        """The value of a local that could stand where it is read, or the node:
        nothing that value reads has changed since."""
        value = self._just_bound(node)
        if value is None:
            return node
        reads = [n for n in own_walk(value) if n.type == "identifier"]
        return value if all(self._is_steady(n) for n in reads) else node

    def _is_steady(self, reader) -> bool:
        """A name with one value for as long as the loops around it do not step."""
        name = ts_text(reader)
        if name not in self.bindings:  # a parameter or a builtin
            return True
        steady = self._length_of(reader) is not None or self._floored(reader) is not None
        return steady or self._loops_over(reader)

    def _is_current(self, reader, width: _Width) -> bool:
        """Does the local hold a value of this step? A width that is a loop index
        changes, so a value from a past step was in range for another width."""
        if not width.name or width.param:
            return True
        return self._loops_over(reader) or self._just_bound(reader) is not None

    def _loops_over(self, reader) -> bool:
        """Is the name only the index of one loop around this read? After that
        loop, or ahead of it in an outer one, it holds an old value."""
        bound = self.bindings.get(ts_text(reader), [])
        if len(bound) != 1 or bound[0][0] != _Bound.INDEX or ts_text(reader) in self.params:
            return False
        loop = bound[0][1].parent
        if loop.type == "for_statement":
            around = loop.child_by_field_name("body")
            return around.start_byte <= reader.start_byte < around.end_byte
        # a comprehension: its element, or a clause further right
        around = loop.parent
        first = next(c for c in around.named_children if c.type == "for_in_clause")
        return (
            around.start_byte <= reader.start_byte < first.start_byte
            or loop.end_byte <= reader.start_byte < around.end_byte
        )

    def _range_of(
        self, node, name: str, width: _Width = NO_WIDTH, chain: int = 0
    ) -> tuple[_Form, _Form] | None:
        """(low, high) with low <= value <= len(name) + high, or None. Holds
        when the guard does: the list then has SET_MIN items or more."""
        linear = self._linear(node, width)
        if linear is None or chain > MAX_INDEX_CHAIN:
            return None
        root, by = linear
        found: tuple[_Form, _Form] | None
        if root is None:
            found = (0, 0), _negated(width.length(by[1]))
        elif self._length_of(root) == name:
            found = width.length(by[1]), (0, 0)
        elif root.type == "identifier":
            found = self._name_range(root, name, width, chain + 1)
        else:
            found = self._extreme_range(root, name, width, chain + 1)
        return None if found is None else (_shift(found[0], by), _shift(found[1], by))

    def _name_range(
        self, reader, name: str, width: _Width, chain: int
    ) -> tuple[_Form, _Form] | None:
        """_range_of a local: it must hold for every binding."""
        local = ts_text(reader)
        if not self._is_current(reader, width):
            return None
        key = (local, name, width)
        if key in self.ranges:
            return self.ranges[key]
        self.ranges[key] = None  # `i = i + 1` reads itself: no bound
        if local in self.params:
            return None
        found = []
        for kind, node in self.bindings.get(local, []):
            if kind == _Bound.INDEX:
                found.append(self._index_range(node, name, width, chain))
            elif kind == _Bound.VALUE:
                found.append(self._range_of(node, name, width, chain))
            else:
                return None
        known = [f for f in found if f is not None]
        if known and len(known) == len(found):
            lows, highs = [low for low, _ in known], [high for _, high in known]
            self.ranges[key] = width.loosest(lows, min), width.loosest(highs, max)
        return self.ranges[key]

    def _index_range(
        self, call, name: str, width: _Width, chain: int
    ) -> tuple[_Form, _Form] | None:
        """_range_of the index of `range(...)` or `enumerate(a)`."""
        callee, args = self._call(call)
        if callee == "enumerate":
            return ((0, 0), (-1, 0)) if ts_text(args[0]) == name else None
        if not args or len(args) > 3:
            return None
        found = [self._range_of(arg, name, width, chain) for arg in args[:2]]
        first, last = (((0, 0), (0, 0)), found[0]) if len(args) == 1 else found
        step = self._literal(args[2]) if len(args) == 3 else 1
        if first is None or last is None or not step:
            return None
        if step > 0:
            return first[0], _shift(last[1], (-1, 0))
        return _shift(last[0], (1, 0)), first[1]

    def _extreme_range(
        self, call, name: str, width: _Width, chain: int
    ) -> tuple[_Form, _Form] | None:
        """_range_of `max(0, i - k)` or `min(i + k, len(a))`."""
        callee, args = self._call(call)
        if callee not in ("max", "min") or not self._plain_args(call, args):
            return None
        found = [self._range_of(arg, name, width, chain) for arg in args]
        known = [f for f in found if f is not None]
        if len(known) < len(found):
            return None
        lows, highs = [low for low, _ in known], [high for _, high in known]
        if callee == "max":  # each argument is a lower bound: take one that is never negative
            best = max(lows, key=lambda f: (width.holds(f), width.lowest(f)))
            return best, width.loosest(highs, max)
        best = max(map(_negated, highs), key=lambda f: (width.holds(f), width.lowest(f)))
        return width.loosest(lows, min), _negated(best)

    @staticmethod
    def _plain_args(call, args) -> bool:
        """Two arguments or more, none of them `key=`."""
        given = call.child_by_field_name("arguments").named_children
        return len(args) > 1 and all(c.type != "keyword_argument" for c in given)

    def _arms(self, node, callee: str, width: _Width) -> list[tuple[Any, _Form]] | None:
        """_linear of a bound, or of each argument when it is a call of callee."""
        node = self._in_place(node)
        called, args = self._call(node)
        parts = args if called == callee and self._plain_args(node, args) else [node]
        found = [self._linear(part, width) for part in parts]
        known = [f for f in found if f is not None]
        return known if len(known) == len(found) else None

    def _widths(self, part: _Slice, name: str) -> Iterator[list[_Width]]:
        """What the bounds of `sum(a[low:high])` may count in: one width, or one
        per remainder of k, when they read both k and `k // 2`."""
        _obj, low, high = part
        yield [NO_WIDTH]
        if low is None or high is None:
            return
        nodes = self._reads(low, high)
        floored = {f.text: f for f in map(self._floored, nodes) if f is not None}
        for f in floored.values():
            yield [_Width(f.text, SET_MIN, param=f.param)]

        names = {ts_text(n): n for n in nodes if n.type == "identifier" and ts_text(n) != name}
        named = (self._name_width(node, name) for node in names.values())
        yield from ([width] for width in named if width is not None)

        for param, divisor in dict.fromkeys((f.param, f.divisor) for f in floored.values()):
            if divisor <= MAX_DIVISOR:
                yield _remainders(param, divisor)

    def _reads(self, low, high) -> list:
        """The nodes of both bounds, and of the values of the locals they read."""
        # quadfix false positive: a worklist: the value of each local is walked once.
        nodes, stack, seen = [], [low, high], set()
        while stack:
            for node in own_walk(stack.pop()):
                nodes.append(node)
                name = ts_text(node) if node.type == "identifier" else ""
                if name and name not in seen:
                    seen.add(name)
                    bound = self.bindings.get(name, [])
                    stack += [value for kind, value in bound if kind == _Bound.VALUE]
        return nodes

    def _name_width(self, node, name: str) -> _Width | None:
        """The width that is a parameter, or the index of a loop around node."""
        local = ts_text(node)
        if local in self.params and local not in self.bindings:
            return _Width(local, SET_MIN, param=local)
        found = self._name_range(node, name, NO_WIDTH, 0) if self._loops_over(node) else None
        if found is None:
            return None
        (least, _), (most, _) = found  # k <= len(a) + most
        return _Width(local, least, spent=1, room=-most)

    def slice_sum(self, call, part: _Slice) -> tuple[Any, str, str, _Width] | None:
        """(loop, its driver, replacement, width) for a `sum(a[low:high])` in a
        loop, or None. A replacement that cuts the window at len(a) comes last."""
        # quadfix false positive: reports O(n*call), but it tries the few names in one slice.
        loop, obj = self._stepped_loop(call), part[0]
        if loop is None or not self._is_list_param(obj):
            return None
        name, cut = ts_text(obj), None
        for widths in self._widths(part, name):
            drivers = {self._driver(loop, width) for width in widths}
            driver = drivers.pop()
            if drivers or driver is None or (driver[1] and driver[0] != name):
                continue  # steps taken off another list say nothing about this one
            if widths[0].param:  # the guard will say so
                widths = [replace(width, spent=driver[1]) for width in widths]
            text = self._sum_text(call, widths, _PastEnd.REFUSED)
            if text is not None:
                return loop, driver[0], text, widths[0]
            text = self._sum_text(call, widths, _PastEnd.CUT) if widths[0].name else None
            if text is not None and cut is None:
                cut = loop, driver[0], text, widths[0]
        return cut

    def _sum_text(self, call, widths: list[_Width], past_end: _PastEnd) -> str | None:
        """The replacement that holds for every one of the widths, or None."""
        texts = []
        for width in widths:
            found = self.prefix_sum(call, width, past_end)
            if found is None:
                return None
            texts.append(found[1])
        return max(texts, key=len)  # the one that tests low <= high, if any must

    def prefix_sum(
        self, call, width: _Width = NO_WIDTH, past_end: _PastEnd = _PastEnd.REFUSED
    ) -> tuple[str, str] | None:
        """(a, replacement) for a `sum(a[low:high])` inside the list, or None."""
        obj, low, high = self._slice_of(call) or (None, None, None)
        if obj is None or not self._is_list_param(obj):
            return None
        name = ts_text(obj)
        inside = self._stays_inside(low, name, width, _PastEnd.REFUSED)
        if not inside or not self._stays_inside(high, name, width, past_end):
            return None
        if self._fixed_width(low, high, width):
            return None

        sums, original = f"_{name}_sums", ts_text(call)
        if low is None:
            return name, f"({sums}[{ts_text(high)}] if {sums} else {original})"
        if high is None:
            return name, f"({sums}[-1] - {sums}[{ts_text(low)}] if {sums} else {original})"
        lo, hi = ts_text(low), ts_text(high)
        # an empty slice (low past high) sums to 0, not to a difference
        test = sums if self._ordered(low, high, name, width) else f"{sums} and ({lo}) <= ({hi})"
        end = hi if past_end == _PastEnd.REFUSED else f"min({hi}, len({name}))"
        return name, f"({sums}[{end}] - {sums}[{lo}] if {test} else {original})"

    def _stays_inside(self, bound, name: str, width: _Width, past_end: _PastEnd) -> bool:
        """Is the bound missing, or within 0..len(a), or past the end only where
        it will be cut?"""
        if bound is None:
            return True
        found = self._range_of(bound, name, width)
        if found is None or not width.holds(found[0]):
            return False
        return past_end == _PastEnd.CUT or width.holds(_negated(found[1]))

    def _fixed_width(self, low, high, width: _Width) -> bool:
        """`a[:3]`, `a[i : i + 2]`, `a[max(0, i - 2) : i]`: already O(1)."""
        # quadfix false positive: reports O(n^2) for the arguments of one max() x one min().
        if high is None:
            return False
        starts = [(None, (0, 0))] if low is None else self._arms(low, "max", width)
        ends = self._arms(high, "min", width)
        return any(
            self._same_root(start, end) and end[1][1] == start[1][1]
            for start, end in itertools.product(starts or (), ends or ())
        )

    @staticmethod
    def _same_root(one, other) -> bool:
        if one[0] is None or other[0] is None:
            return one[0] is other[0]
        return ts_text(one[0]) == ts_text(other[0])

    def _ordered(self, low, high, name: str, width: _Width) -> bool:
        """Is low <= high whenever the guard holds?"""
        # quadfix false positive: reports O(n^2) for the arguments of one max() x one min().
        starts, ends = self._arms(low, "max", width), self._arms(high, "min", width)
        if not width.name or starts is None or ends is None:
            return False
        lowest, highest = self._range_of(high, name, width), self._range_of(low, name, width)
        if lowest is None or highest is None:
            return False
        for start, end in itertools.product(starts, ends):
            if self._same_root(start, end):
                gap = _shift(end[1], _negated(start[1]))
            elif start[0] is None:  # `max(0, ...)`: against the least high
                gap = _shift(lowest[0], _negated(start[1]))
            elif end[0] is not None and self._length_of(end[0]) == name:
                gap = _shift(end[1], _negated(highest[1]))
            else:
                return False
            if not width.holds(gap):
                return False
        return True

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
        loop = self._stepped_loop(test)
        driver = None if loop is None else self._driver(loop)
        return None if driver is None else (loop, driver[0])

    def _stepped_loop(self, test) -> Any:
        """The outermost loop, when each of its steps runs the test, or None."""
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
        return loop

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


def _width_check(name: str, driver: str, spent: int) -> str:
    """Narrower windows are cheap to sum; so are the few steps of wide ones."""
    if spent > 1 and not name.isidentifier():
        name = f"({name})"  # `2 * k // 2` is not `2 * (k // 2)`
    if spent == 1:
        return f"{SET_MIN} <= {name} <= len({driver}) - {SET_MIN}"
    check = f"{SET_MIN} <= {name}"
    return f"{check} and {spent} * {name} <= len({driver}) - {SET_MIN}" if spent else check


def _int_guard(
    container: str,
    driver: str,
    facts: _IntFacts,
    steps: int,
    widths: dict[str, int] | None = None,
) -> str:
    """The run-time condition of a rewrite: cheap checks first, item scans last.
    The driver must hold `steps` items: fewer do not repay the set."""
    # dict.fromkeys: ordered, and the driver is often the container itself
    long = dict.fromkeys((container, driver))
    lists = dict.fromkeys((*long, *sorted(facts.lists)))
    checks = [f"type({p}) is list" for p in lists]
    checks += [f"len({p}) >= {steps if p == driver else SET_MIN}" for p in long]
    checks += [f"type({p}) in (int, bool)" for p in sorted(facts.scalars)]
    checks += [_width_check(k, driver, spent) for k, spent in (widths or {}).items()]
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
    groups: dict[tuple[int, str], tuple[Any, str, list, dict[str, int], set[str]]] = {}
    for call, part in scan.sums:
        found = scan.slice_sum(call, part)
        # a loop that stops early summed short slices only: nothing to repay
        # the pass over the whole list with
        if found is None or scan.exits_of(found[0]):
            continue
        loop, driver, text, width = found
        name = ts_text(part[0])
        group = groups.setdefault((loop.start_byte, name), (loop, driver, [], {}, set()))
        group[2].append((call, text))
        if width.param:
            group[4].add(width.param)
            group[3][width.name] = max(width.spent, group[3].get(width.name, 0))

    for (_start, name), (loop, driver, uses, widths, scalars) in groups.items():
        anchor, facts = scan.anchor(loop), _IntFacts(scalars=scalars)
        facts.add(scan.required)
        if anchor is None or f"_{name}_sums" in scan.names | scan.params:
            continue
        if facts.scalars & (facts.lists | {name, driver}):
            continue  # no argument is both a list and an int: the guard never holds
        pos, indent = anchor
        guard = _int_guard(name, driver, facts, SET_MIN, widths)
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


def _is_empty_list_init(node) -> bool:
    """`[]` or `list()`: the fresh list a growing `seen` starts as."""
    if node is None:
        return False
    if node.type == "list":
        return not [c for c in node.named_children if c.type != "comment"]
    if node.type == "call":
        func = node.child_by_field_name("function")
        return (
            func is not None
            and func.type == "identifier"
            and ts_text(func) == "list"
            and not positional_args(node)
        )
    return False


def _plain_read(node) -> bool:
    """An identifier or attribute chain: no call, no side effect."""
    while node is not None:
        if node.type == "identifier":
            return True
        if node.type != "attribute":
            return False
        node = node.child_by_field_name("object")
    return False


def _in_return(node) -> bool:
    parent = node.parent
    while parent is not None and parent.type != "function_definition":
        if parent.type == "return_statement":
            return True
        parent = parent.parent
    return False


def _seen_append(node, name: str):
    """(call, statement, argument) of the sole `name.append(EXPR)` in an if
    body, or None when the body is anything else."""
    consequence = node.child_by_field_name("consequence")
    if node.child_by_field_name("alternative") is not None or consequence is None:
        return None
    stmts = [c for c in consequence.named_children if c.type != "comment"]
    if len(stmts) != 1 or stmts[0].type != "expression_statement":
        return None
    call = stmts[0].named_children[0] if stmts[0].named_children else None
    if call is None or call.type != "call":
        return None
    func = call.child_by_field_name("function")
    args = positional_args(call)
    if (
        func is None
        or func.type != "attribute"
        or ts_text(func.child_by_field_name("object")) != name
        or ts_text(func.child_by_field_name("attribute")) != "append"
        or len(args) != 1
    ):
        return None
    return call, stmts[0], args[0]


def _growing_membership_inits(body, params) -> dict[str, Any]:
    """Local names initialised to `[]` in the function body."""
    inits: dict[str, Any] = {}
    for stmt in body.named_children:
        if stmt.type != "expression_statement" or not stmt.named_children:
            continue
        node = stmt.named_children[0]
        if node.type != "assignment":
            continue
        left = node.child_by_field_name("left")
        right = node.child_by_field_name("right")
        if left.type == "identifier" and _is_empty_list_init(right):
            name = ts_text(left)
            if name not in params:
                inits[name] = node
    return inits


def _enclosing_for(node):
    """Nearest enclosing for statement, or None when the first loop is a while."""
    loop = node.parent
    while loop is not None and loop.type not in ("for_statement", "while_statement"):
        loop = loop.parent
    return loop if loop is not None and loop.type == "for_statement" else None


def _growing_membership_matches(body, inits: dict[str, Any]) -> dict[str, list[tuple]]:
    """`if x not in seen: seen.append(x)` guarded checks inside for loops."""
    found: dict[str, list[tuple]] = {}
    for node in own_walk(body):
        if node.type != "if_statement":
            continue
        condition = node.child_by_field_name("condition")
        if condition is None or condition.type != "comparison_operator":
            continue
        kids = condition.children
        if len(kids) != 3 or kids[1].type != "not in" or kids[2].type != "identifier":
            continue
        name = ts_text(kids[2])
        if name not in inits:
            continue
        append = _seen_append(node, name)
        if append is None:
            continue
        call, stmt, arg = append
        if ts_text(arg) != ts_text(kids[0]) or not _plain_read(kids[0]):
            continue
        loop = _enclosing_for(node)
        if loop is None:
            continue
        found.setdefault(name, []).append((node, call, stmt, kids[0], loop))
    return found


def _span(node) -> tuple[int, int]:
    return (node.start_byte, node.end_byte)


def _growing_membership_allowed(body, name: str, init, items: list[tuple]) -> set[tuple[int, int]]:
    """Spans of the list where it is initialised, tested or appended."""
    allowed = {_span(init.child_by_field_name("left"))}
    for node, call, _stmt, _expr, _loop in items:
        condition = node.child_by_field_name("condition")
        allowed.add(_span(condition.children[2]))
        allowed.add(_span(call.child_by_field_name("function").child_by_field_name("object")))
    return allowed


def _growing_membership_clean(body, name: str, allowed: set[tuple[int, int]]) -> bool:
    """Every other use of the name is a read inside a return statement."""
    return not any(
        node.type == "identifier"
        and ts_text(node) == name
        and _span(node) not in allowed
        and not _in_return(node)
        for node in own_walk(body)
    )


def _growing_membership_facts(scan, items: list[tuple]) -> _IntFacts | None:
    facts = _IntFacts()
    for item in items:
        fact = scan.int_facts(item[3])
        if fact is None:
            return None
        facts.add(fact)
    return facts


def _append_update_edit(fn_node, scan, stmt, expr, set_name: str, name: str, note: str):
    """Edit that inserts `set_name.add(expr)` after an append, or None to abort."""
    line = scan.line_start(stmt)
    if line is None:
        return None
    _stmt_pos, stmt_indent = line
    text = fn_node.text
    rel = stmt.end_byte - fn_node.start_byte
    newline = text.find(b"\n", rel)
    if newline < 0:
        newline = len(text)
    tail = text[rel:newline].strip()
    if tail and not tail.startswith(b"#"):
        return None
    update = (
        f"\n{stmt_indent}if {set_name} is not {name}:\n"
        f"{stmt_indent}    {set_name}.add({ts_text(expr)})"
    )
    return MechanicalEdit(
        fn_node.start_byte + newline,
        fn_node.start_byte + newline,
        update,
        stmt.start_point[0] + 1,
        GROWING_MEMBERSHIP,
        note,
        "",
    )


def _growing_membership_setup(scan, body, name: str, items: list[tuple], init):
    """Set-up edit for a growing list whose membership can be indexed by a set."""
    loop = items[0][4]
    # the list may only be initialised, tested, appended inside the matched
    # ifs, and read inside return statements; anything else could desynchronise the set
    allowed = _growing_membership_allowed(body, name, init, items)
    if not _growing_membership_clean(body, name, allowed):
        return None
    set_name = f"_{name}_set"
    if set_name in scan.names or set_name in scan.params:
        return None
    driver_found = scan._driver(loop)
    if driver_found is None:
        return None
    driver, _ = driver_found
    facts = _growing_membership_facts(scan, items)
    if facts is None:
        return None
    anchor = scan.anchor(loop)
    if anchor is None:
        return None
    pos, indent = anchor
    guard = _int_guard(driver, driver, facts, SET_MIN)
    note = f"growing membership on `{name}` in a loop -> a set alongside, int-guarded"
    setup = MechanicalEdit(
        pos,
        pos,
        f"{set_name} = set() if {guard} else {name}\n{indent}",
        loop.start_point[0] + 1,
        GROWING_MEMBERSHIP,
        note,
        "",
    )
    return set_name, note, setup


def _growing_membership_edits(fn_node) -> Iterator[list[MechanicalEdit]]:
    """`seen = []` and `if x not in seen: seen.append(x)` in one loop: keep a
    set of seen items alongside the list, guarded to lists of ints. The list
    stays the observable result; the set is only the membership index."""
    # quadfix false positive: reports O(n^2) for the setup check per candidate list,
    # but each candidate is one `seen = []` local of the one function being scanned.
    if fn_node.type != "function_definition":
        return
    body = fn_node.child_by_field_name("body")
    if body is None:
        return
    scan = _MembershipScan(fn_node)
    if scan.opaque:
        return
    # _MembershipScan only resolves int locals when it has parameter tests;
    # the growing list is a local, so resolve them here too.
    if not scan.int_locals:
        scan.int_locals = scan._resolve_ints()

    inits = _growing_membership_inits(body, scan.params)
    if not inits:
        return
    found = _growing_membership_matches(body, inits)

    for name, items in found.items():
        if len({(item[4].start_byte, item[4].end_byte) for item in items}) != 1:
            continue
        candidate = _growing_membership_setup(scan, body, name, items, inits[name])
        if candidate is None:
            continue
        set_name, note, setup = candidate
        edits = [setup]
        for node, _call, stmt, expr, _loop in items:
            target = node.child_by_field_name("condition").children[2]
            edits.append(
                MechanicalEdit(
                    target.start_byte,
                    target.end_byte,
                    set_name,
                    target.start_point[0] + 1,
                    GROWING_MEMBERSHIP,
                    note,
                    "",
                )
            )
            update = _append_update_edit(fn_node, scan, stmt, expr, set_name, name, note)
            if update is None:
                break
            edits.append(update)
        else:
            yield edits


def _guarded_edits(fn_node) -> Iterator[list[MechanicalEdit]]:
    if fn_node.type != "function_definition":  # module-level code has no parameters
        return
    yield from _growing_membership_edits(fn_node)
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
