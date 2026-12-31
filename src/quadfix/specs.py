"""SAIR: semantic specifications, written from the mathematical definitions."""

from __future__ import annotations

import bisect
import functools
import itertools
import math
import operator
import random
import re
from collections.abc import Iterable
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction

from .common import copy_args, lists, run_safe, same_behaviour

# ============================================================================
# 1. SAIR - semantic specifications
# ============================================================================


# `<function f at 0x7f...>`: differs from run to run, and says nothing
ADDRESS_RE = re.compile(r"(?<=[<\w]) at 0x[0-9a-fA-F]+(?=>)")


@dataclass
class Counterexample:
    args: tuple
    expected: object
    actual: object
    note: str = ""  # set when the comparison could not finish: inconclusive, not a mismatch

    def __str__(self) -> str:
        shown = ", ".join(repr(a) for a in self.args)
        if self.note:
            text = f"f({shown}) inconclusive: {self.note}"
        else:
            raised = "" if self.actual[0] == "ok" else " (raised)"
            text = f"f({shown}) expected {self.expected!r}, got {self.actual[1]!r}{raised}"
        return ADDRESS_RE.sub("", text)


@dataclass(frozen=True)
class ProofDomain:
    """Input space for --prove: integer lists, optionally a window k."""

    with_k: bool = False  # second argument k, enumerated concretely 1..n+1
    nonneg: bool = False  # values constrained to be >= 0
    with_target: bool = False  # second argument t, any integer (symbolic)
    with_int: bool = False  # one symbolic integer argument (not a list)
    with_list: bool = False  # second argument a list of any length 0..n (symbolic)
    with_funcs: bool = False  # trailing (g, f) callables after the symbolic integer
    nested: bool = False  # argument is a list of lists or strings: integer lists cannot reach it


class ItemOrder(Enum):
    EXACT_INT = "exact int"  # the guard admits exact int/bool items only
    TOTAL = "total order"  # also NaN-free floats beside ints, or str alone: `<` is total
    ANY = "any"  # every item: the rewrite agreed on widened items; only scalar floors are guarded


class Spec:
    """A problem defined by an oracle plus the input sets used to check it."""

    def __init__(
        self,
        name,
        arity_,
        description,
        oracle,
        exhaustive,
        random_cases,
        worst,
        proof_domain=ProofDomain(),
        timed=False,
        guarded=False,
        items=ItemOrder.EXACT_INT,
        min_len=0,
    ):
        self.name = name
        self.arity = arity_
        self.description = description
        self.oracle = oracle
        self._exhaustive = exhaustive  # () -> iterable of arg tuples
        self._random = random_cases  # rng -> iterable of arg tuples
        self.worst = worst  # (n, rng) -> iterable of arg tuples
        self.proof_domain = proof_domain  # input space for --prove
        # work hides in C builtins on a container the static pass cannot type (a
        # parameter): always time the worst case, not only when the bound exceeds it
        self.timed = timed
        # the linear mechanisms for this problem assume exact types (int/bool
        # arithmetic, str): a subclass may redefine + or -, so the linear form
        # is only valid behind the exact-type guard (with the naive scan as
        # fallback) that every guarded library impl carries. Synthesized
        # (unguarded) replacements must not take over: replacement_for keeps
        # the library form for these specs.
        self.guarded = guarded
        # which items an int guard may also admit (ItemOrder.TOTAL: NaN-free
        # floats and str, for problems defined by `<` alone, such as sorting)
        self.items = items
        # shortest flat list an int guard sends to the replacement: below it the
        # guard costs more than it saves. Some case must reach it, or a rewrite
        # is verified on the original body alone
        self.min_len = min_len
        self._cases = None
        # before all cases are computed: [args still to draw, cases computed so far]
        self._partial = None
        self._n_exhaustive = 0  # how many of the cases are exhaustive, once drawn

    def cases(self):
        """Exhaustive and random cases with their expected outputs, computed once."""
        if self._cases is None:
            # draining iter_cases fills self._cases
            for _case in self.iter_cases():
                pass
        return self._cases

    def iter_cases(self):
        """cases() in order, each drawn and its oracle run on first need: a caller that stops
        at the first mismatch (identify, verify) never pays for the rest, e.g. a
        brute-force oracle over every case of a spec the function is not."""
        if self._cases is not None:
            yield from itertools.chain(*self._cases)
            return

        if self._partial is None:
            self._partial = [self._draw(), []]
        partial = self._partial

        # extend the shared frontier only: interleaved iterators reuse its cases
        i, done = 0, partial[1]
        while i < len(done) or self._extend(partial):
            yield done[i]
            i += 1

    def _draw(self):
        """The args of every case, one at a time; the seed gives the same ones each time."""
        n = 0
        for args in self._exhaustive():
            yield args
            n += 1
        self._n_exhaustive = n
        yield from self._random(random.Random(1234))

    def _extend(self, partial: list) -> bool:
        """Compute one more case; False when there is none left."""
        source, done = partial
        try:
            for args in source:
                done.append((args, self.oracle(*copy_args(args))))
                return True
        except BaseException:
            # e.g. Ctrl-C: a generator that raised is dead and would end the cases here
            partial[0] = itertools.islice(self._draw(), len(done), None)
            raise

        self._cases = (done[: self._n_exhaustive], done[self._n_exhaustive :])
        self._partial = None
        return False

    def behaviour(self, fn, args: tuple):
        """What fn does on args; TargetSpec budgets the call."""
        return run_safe(fn, args)

    def proof_view(self, fn):
        """fn as proof_domain calls it; an adapted spec reorders the arguments."""
        return fn

    def verify(self, fn) -> tuple[Counterexample | None, int]:
        """First counterexample in (exhaustive, then random) order, or None."""
        checked = 0
        for args, expected in self.iter_cases():
            got = self.behaviour(fn, args)
            if not same_behaviour(got, ("ok", expected)):
                return Counterexample(args, expected, got), 0
            checked += 1
        return None, checked

    def agrees(self, fn, cex: Counterexample) -> bool:
        return same_behaviour(self.behaviour(fn, cex.args), ("ok", cex.expected))


COARSE_BLOCK = 64  # block size of the coarse diff
ASCII_LIMIT = 0x80  # first byte value that is not ASCII
NAN = float("nan")  # one shared object: identity matters for set()
UNHASHABLE = [0]


class OffsetInt(int):
    """An int subclass whose + and - are off by one: 1 + 1 is 3.

    `isinstance(x, int)` admits it; `x.__class__ in (int, bool)` does not. A
    fast path guarded by isinstance computes wrong sums, so specs whose linear
    form needs exact ints include one in their cases.
    """

    def __add__(self, other):
        return OffsetInt(int(self) + int(other) + 1)

    __radd__ = __add__

    def __sub__(self, other):
        return OffsetInt(int(self) - int(other) + 1)

    def __rsub__(self, other):
        return OffsetInt(int(other) - int(self) + 1)

    __hash__ = int.__hash__


CJK_BASE = 0x4E00  # first CJK ideograph: a large run of distinct characters
PARTITION_CUTOFF = 12288  # partition_labels_last: characters below which rindex (C) wins
PARTITION_SCALE = 50  # characters per size unit of partition_labels: 250 * 50 > the cutoff
FIGURATE_SCALE = 1000  # value per size unit of figurate_intersection: the lists grow as sqrt(value)
SORT_WIDE = 10**12  # comparison_sort ints span +-this: a counting sort cannot index them
OPTIMAL_MERGE_MAX_FILES = 10  # the exhaustive merge oracle: 10 files ~0.15 s, 12 files ~1.3 s
RELATION_LIMIT = 2_000_000  # coefficient vectors the shortest-relation box scan may visit


# ---- wider item types --------------------------------------------------
# Spec cases hold ints; a rewrite verified on them may still differ from the
# original on other items (a stack assumes a total order, NaN has none). Each
# kind maps the ints of a flat list, a list of int rows, a deeper list tree, a
# list of tuples, bytes, text or a scalar int item by item, so a case keeps its shape.
STR_SHIFT = 10**20  # ints in (-STR_SHIFT, STR_SHIFT) map to zero-padded digits
STR_DIGITS = 21  # digits of 2 * STR_SHIFT - 1: equal width keeps the order
WIDEN_CASES = 300  # exhaustive cases widened per kind: small, cheap, varied
WIDEN_RANDOM = 100  # random cases added: bytes arguments appear only there
BYTES_TEXT = "latin-1"  # bytes -> str of the same code points, order kept


class Widening(Enum):
    STR = "str"  # 3 -> "100000000000000000003": total order, hashable
    NAN = "float/NaN"  # 0 -> nan, 1 -> 1.5, 3 -> 3.0: NaN breaks the total order
    TUPLE = "tuple"  # 3 -> (3,): total order, hashable, no arithmetic
    SET = "set"  # 0 -> frozenset(), 3 -> frozenset({3}): a partial order
    LIST = "list"  # 3 -> [3]: total order, unhashable


class ArgShape(Enum):
    FLAT = "flat"  # [2, 0, 1]
    NESTED = "nested"  # [[2, 0], [], [1]]: rows of ints
    BYTES = "bytes"  # b"\x02\x00": str -> the same text, others -> a list
    SCALAR = "scalar"  # 3: an exact int argument (a size, a target), mapped alone
    TREE = "tree"  # [1, [2, [0]]]: lists of any depth, int leaves (game trees)
    INT_STR = "int_str"  # [1, "a", 0]: ints beside strings (hashable-item specs)
    INT_FLOAT = "int_float"  # [1, 0.5, nan]: ints beside floats (sums, orders)
    INT_STR_FLOAT = "int_str_float"  # [1, "a", 0.5]: ints beside both
    TUPLE_ROWS = "tuple_rows"  # [(0, 1), 2]: ints and flat int tuples (points, spans)
    TUPLE_TREE = "tuple_tree"  # [(0, 1), (2, [3])]: a list of tuples/lists, int leaves
    TEXT = "text"  # "ab": str -> its characters, others -> a list of the code points
    KEYED_ROWS = "keyed_rows"  # [{"a": 1, "b": 0}]: dict rows of ints, keyed by the next argument


class Nodes(Enum):
    """Container types a tree may use below its top-level list."""

    LISTS = (list,)
    LISTS_AND_TUPLES = (list, tuple)


FRACTION = 1.5  # no whole float: `i + a[i]` steps past an index it is compared with


def _widen_item(v: int, kind: Widening):
    if kind is Widening.STR:
        return str(v + STR_SHIFT).zfill(STR_DIGITS)
    if kind is Widening.NAN:
        return NAN if v == 0 else FRACTION if v == 1 else float(v)
    if kind is Widening.TUPLE:
        return (v,)
    if kind is Widening.SET:
        return frozenset({v}) if v else frozenset()
    return [v]


def _int_items(x) -> bool:
    # a list of exact ints (bools excluded: 1 == True), each in the str map's range
    return type(x) is list and all(type(v) is int and -STR_SHIFT < v < STR_SHIFT for v in x)


# the item type a mixed-list shape keeps as it is
MIXED_KEPT = {
    ArgShape.INT_STR: (str,),
    ArgShape.INT_FLOAT: (float,),
    ArgShape.INT_STR_FLOAT: (str, float),
}


def _ints_beside(x, kept: tuple) -> bool:
    # exact ints in the str map's range and exact `kept` items, at least one of each
    # quadfix false positive: reports a membership test on a list inside the comprehension,
    # but `kept` holds at most two types (MIXED_KEPT), so it is O(1) per item: linear in x.
    ints = [v for v in x if type(v) not in kept]
    return len(ints) < len(x) and bool(ints) and _int_items(ints)


def _int_row(r) -> bool:
    # an item of a TUPLE_ROWS list, leaves already checked: an int or a flat tuple
    return type(r) is int or (type(r) is tuple and all(type(v) is int for v in r))


def _keyed_rows(x: list) -> bool:
    # exact dicts whose values are exact ints in the str map's range, at least one value
    return all(type(r) is dict and _int_items(list(r.values())) for r in x) and any(x)


def _int_tree(x, nodes: Nodes = Nodes.LISTS) -> bool:
    """x is an acyclic tree of `nodes` containers whose leaves, at any depth,
    are exact ints in the str map's range, at least one. Iterative: deep trees
    pass the recursion limit; a node on its own path (a cycle) is not a tree,
    a shared one is."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    on_path, done, found = set(), set(), False
    stack = [(x, False)]
    while stack:
        v, leaving = stack.pop()
        if leaving:
            on_path.discard(id(v))
            done.add(id(v))
            continue
        if type(v) is int and -STR_SHIFT < v < STR_SHIFT:
            found = True
            continue
        if type(v) not in nodes.value or id(v) in on_path:
            return False
        if id(v) not in done:
            on_path.add(id(v))
            stack.append((v, True))
            stack.extend((c, False) for c in v)
    return found


def _widen_tree(x: list, kind: Widening) -> list:
    """Iterative copy with every int leaf mapped: deep trees pass the recursion
    limit. Tuples are filled as lists, then frozen deepest first: a child
    placeholder is always created after its parent's, so reversed order works."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    out: list = []
    stack = [(x, out)]
    frozen = []  # (parent, index) of each tuple placeholder, parents first
    while stack:
        src, dst = stack.pop()
        for v in src:
            if type(v) not in Nodes.LISTS_AND_TUPLES.value:
                dst.append(_widen_item(v, kind))
                continue
            dst.append([])
            stack.append((v, dst[-1]))
            if type(v) is tuple:
                frozen.append((dst, len(dst) - 1))

    for parent, i in reversed(frozen):
        parent[i] = tuple(parent[i])
    return out


# what a widened string may stand beside: other strings, sizes, unmapped arguments
BESIDE_TEXT = (None, ArgShape.TEXT, ArgShape.SCALAR)


def _arg_shape(x) -> ArgShape | None:
    """Shape of an argument on its own, None for anything widen_args leaves
    (bools, floats, empty containers, mixed nesting)."""
    if type(x) is str:
        return ArgShape.TEXT
    if type(x) is int:
        return ArgShape.SCALAR if -STR_SHIFT < x < STR_SHIFT else None
    if type(x) is bytes:
        return ArgShape.BYTES if x else None
    if type(x) is not list or not x:
        return None
    return _list_shape(x)


def _arg_shapes(args: tuple) -> list[ArgShape | None]:
    """Shape per argument; a label (_has_label) stays as it is."""
    found = [_arg_shape(x) for x in args]
    return _without_text(found) if _has_label(found) else found


def _has_label(found: list) -> bool:
    """A string beside a mapped container is no sequence of its own but a field
    name (sort_by_key) or an item (remove_all)."""
    return ArgShape.TEXT in found and any(shape not in BESIDE_TEXT for shape in found)


def _without_text(found: list) -> list[ArgShape | None]:
    return [None if shape is ArgShape.TEXT else shape for shape in found]


def _shaped_base(spec) -> list[tuple[tuple, list]]:
    """(args, shape per argument) for the widen base. A string that is a label in
    one case is one in all: sort_by_key([], "a") has no rows to show it."""
    shaped = [(args, [_arg_shape(x) for x in args]) for args in _widen_base(spec)]
    if any(_has_label(found) for _args, found in shaped):
        return [(args, _without_text(found)) for args, found in shaped]
    return shaped


def _list_shape(x: list) -> ArgShape | None:
    # a non-empty list: flat ints first, then ints beside strings, then nestings
    if _int_items(x):
        return ArgShape.FLAT
    # first match wins: [1, "a"] is INT_STR, [1, "a", 0.5] INT_STR_FLOAT
    for shape, kept in MIXED_KEPT.items():
        if _ints_beside(x, kept):
            return shape
    if all(_int_items(r) for r in x) and any(x):
        return ArgShape.NESTED
    if _keyed_rows(x):
        return ArgShape.KEYED_ROWS
    if _int_tree(x):
        return ArgShape.TREE
    if _int_tree(x, Nodes.LISTS_AND_TUPLES):
        return ArgShape.TUPLE_ROWS if all(_int_row(r) for r in x) else ArgShape.TUPLE_TREE
    return None


def _widen_keyed(x: list, kind: Widening) -> list:
    # values only: the keys still name the fields the key argument picks
    return [{f: _widen_item(v, kind) for f, v in r.items()} for r in x]


def _widen_text(x: str, kind: Widening) -> list:
    if kind is Widening.STR:
        return list(x)
    return [_widen_item(ord(c), kind) for c in x]


def _widen_arg(x, shape: ArgShape | None, kind: Widening):
    if shape is None:
        return x
    if shape is ArgShape.TEXT:
        return _widen_text(x, kind)
    if shape is ArgShape.SCALAR:
        return _widen_item(x, kind)
    if shape is ArgShape.NESTED:
        return [[_widen_item(v, kind) for v in r] for r in x]
    if shape is ArgShape.KEYED_ROWS:
        return _widen_keyed(x, kind)
    if shape in (ArgShape.TREE, ArgShape.TUPLE_ROWS, ArgShape.TUPLE_TREE):
        return _widen_tree(x, kind)
    if shape in MIXED_KEPT:
        kept = MIXED_KEPT[shape]
        return [v if type(v) in kept else _widen_item(v, kind) for v in x]
    if shape is ArgShape.BYTES and kind is Widening.STR:
        return x.decode(BYTES_TEXT)
    return [_widen_item(v, kind) for v in x]


def widen_args(args: tuple, kind: Widening) -> tuple | None:
    """args with every flat int list, list of int rows, bytes and text mapped to
    `kind` items; None when no argument has such a shape."""
    return _widen_shaped(args, _arg_shapes(args), kind)


def _widen_shaped(args: tuple, found: list, kind: Widening) -> tuple | None:
    if all(shape is None for shape in found):
        return None
    return tuple(_widen_arg(x, shape, kind) for x, shape in zip(args, found, strict=True))


def _widen_base(spec) -> list[tuple]:
    # the first exhaustive cases plus seeded random ones (spec.cases is cached)
    ex, rd = spec.cases()
    return [args for args, _ in ex[:WIDEN_CASES]] + [args for args, _ in rd[:WIDEN_RANDOM]]


def widened_positions(spec) -> list[int]:
    """Argument positions that widened_cases maps."""
    return sorted(widened_shapes(spec))


def widened_shapes(spec) -> dict[int, set[ArgShape]]:
    """Argument position -> the shapes widened_cases maps there."""
    out: dict[int, set[ArgShape]] = {}
    for _args, found in _shaped_base(spec):
        for i, shape in enumerate(found):
            if shape is not None:
                out.setdefault(i, set()).add(shape)
    return out


def scalar_floors(spec) -> dict[int, int]:
    """Argument position -> the smallest value the spec's cases verify there, for
    SCALAR arguments never verified below zero (sizes, counts): window verifies
    k >= 1 only, so {1: 1}. Below the floor a user's original may do anything
    (max() of an empty slice raises, a negative slice sums), so the guard runs
    the original body there. Scalars verified below zero get no floor."""
    # quadfix false positive: reports O(n*spec), but the outer loop is over the
    # spec's argument positions (a few): one pass over the cases per scalar.
    ex, rd = spec.cases()
    every = [args for args, _ in ex] + [args for args, _ in rd]
    floors = {}
    for i, shapes_ in widened_shapes(spec).items():
        if ArgShape.SCALAR not in shapes_:
            continue
        low = min(args[i] for args in every if i < len(args) and type(args[i]) is int)
        if low >= 0:
            floors[i] = low
    return floors


def scalar_orders(spec) -> list[tuple[int, int]]:
    """Pairs (i, j) of int scalar arguments with args[i] <= args[j] in every case and not
    always equal: ncr(n, r) -> [(1, 0)]. What a user's function does for r > n (return
    0, raise) was never compared; analysis.queue_whole_edit guards it if a probe differs."""
    # quadfix false positive: reports O(n^3) for argument pairs x cases, but a spec has at most
    # a few int scalars: one pass over its fixed cases per pair.
    ex, rd = spec.cases()
    every = [args for args, _ in ex + rd]
    scalars = [i for i, shapes_ in widened_shapes(spec).items() if ArgShape.SCALAR in shapes_]
    return [
        (i, j)
        for i, j in itertools.permutations(sorted(scalars), 2)
        if all(len(a) > max(i, j) and type(a[i]) is type(a[j]) is int for a in every)
        and all(a[i] <= a[j] for a in every)
        and any(a[i] < a[j] for a in every)
    ]


def broken_order_cases(spec, i: int, j: int) -> list[tuple]:
    """The widen base with args[i] < args[j] swapped, above both floors:
    ncr(3, 1) -> ncr(1, 3)."""
    # quadfix false positive: a spec input generator: one copy of the few arguments per fixed
    # case, never run on the analysed program.
    floors = scalar_floors(spec)
    out = []
    for args in _widen_base(spec):
        low, high = args[i], args[j]
        if low < high and low >= floors.get(j, low) and high >= floors.get(i, high):
            swapped = list(args)
            swapped[i], swapped[j] = high, low
            out.append(tuple(swapped))
    return out


def _is_rows(x) -> bool:
    return type(x) is list and all(type(r) in (list, tuple) for r in x)


def row_widths(spec) -> dict[int, int]:
    """Arguments that are lists of rows, every row of every case equally wide: points
    [[0, 1], [2, 0]] -> {0: 2}. What a function does with [[0, 1, 2]] was never compared."""
    # quadfix false positive: reports O(n^2) for arguments x cases x rows: one pass over the
    # spec's fixed cases per argument.
    ex, rd = spec.cases()
    every = [args for args, _ in ex + rd]
    out = {}
    for i in range(min(map(len, every), default=0)):
        if all(_is_rows(args[i]) for args in every):
            widths = {len(row) for args in every for row in args[i]}
            if len(widths) == 1:
                out[i] = widths.pop()
    return out


def other_width_cases(spec, i: int) -> list[tuple]:
    """Cases with every row of argument i one item shorter, and one longer (its index):
    [[3, 1], [3, 1]] -> [[3], [3]] and [[3, 1, 0], [3, 1, 1]]."""
    # quadfix false positive: a spec input generator: one copy of the rows per fixed case,
    # never run on the analysed program.
    out = []
    for args in _widen_base(spec)[::CONTAINER_STEP]:
        shorter = [row[:-1] for row in args[i]]
        longer = [type(row)((*row, k)) for k, row in enumerate(args[i])]
        out += [(*args[:i], rows, *args[i + 1 :]) for rows in (shorter, longer)]
    return out


CONTAINER_STEP = 4


def argument_cases(spec) -> list[tuple]:
    """Cases that show what a function leaves in its arguments, a CONTAINER_STEP-th of
    the widen base: an in-place sort changes nearly every list."""
    return _widen_base(spec)[::CONTAINER_STEP]


CONSTANT_SHARE = 0.3  # of a case's items replaced by one constant


def _with_constant(x, c, rng: random.Random):
    """x with some items replaced by c: `[1, [2, 0]]` and 99 -> `[1, [99, 0]]`; in a text
    argument, some characters: `"abb"` and `"*"` -> `"a*b"`."""
    if isinstance(x, (list, tuple)):
        return type(x)([_with_constant(y, c, rng) for y in x])
    return c if type(x) is type(c) and rng.random() < CONSTANT_SHARE else x


def _argument_with(x, c, rng: random.Random):
    if type(x) is str and type(c) is str and len(c) == 1:
        return "".join(c if rng.random() < CONSTANT_SHARE else y for y in x)
    return _with_constant(x, c, rng)


def constant_cases(base: list[tuple], constants: list) -> list[tuple]:
    """The cases with each constant among their items. A spec's own values say nothing
    about `if 99 in a` or `p[j] == "*"`."""
    # quadfix false positive: a spec input generator: one copy of a fixed case per constant,
    # never run on the analysed program.
    rng = random.Random(0)
    pairs = [(c, args) for c in constants for args in base]
    changed = [(args, tuple(_argument_with(x, c, rng) for x in args)) for c, args in pairs]
    return [new for old, new in changed if new != old]


COMMON_INT = 2  # 0, 1, -1, 2 are in any code: outside a spec's cases they are invalid input


def _case_values(spec) -> set:
    """Every int and text the spec's cases hold, at any depth."""
    ex, rd = spec.cases()
    stack: list = [args for args, _ in ex + rd]
    found = set()
    # quadfix false positive: a worklist: each item of the fixed cases is visited once.
    while stack:
        x = stack.pop()
        if isinstance(x, (list, tuple)):
            stack.extend(x)
        elif type(x) in (int, str):
            found.add(x)
            found.update(x if type(x) is str else ())
    return found


def untried_constants(spec, constants: list) -> list:
    """The constants that no case of the spec shows: 99 for a spec of items 0..3. An int
    with its neighbours: `if x > 99` is true from 100 on."""
    # quadfix false positive: three values per constant: linear.
    tried = _case_values(spec)
    tried.update(range(-COMMON_INT, COMMON_INT + 1))
    new = [c for c in constants if c not in tried]
    return [x for c in new for x in ((c - 1, c, c + 1) if type(c) is int else (c,))]


def above_floors(spec, args: tuple) -> bool:
    """Is every size and count one the spec takes: k >= 1 for window?"""
    return all(type(args[i]) is not int or args[i] >= f for i, f in scalar_floors(spec).items())


def longest_case(spec) -> int:
    """Items in the longest list or text of any case."""
    ex, rd = spec.cases()
    sized = (x for args, _ in ex + rd for x in args if isinstance(x, (list, tuple, str, bytes)))
    return max(map(len, sized), default=0)


def container_cases(spec) -> list[tuple[int, tuple]]:
    """(argument position, args) with one int list as another sequence: `[2, 0]` as
    `(2, 0)`, and as `range(2)`, which has no `+`, no `.copy()` and a stricter `.index()`.
    Every CONTAINER_STEP-th case: what a container lacks shows on almost any of them."""
    # quadfix false positive: a spec input generator: two copies of a list per fixed case,
    # never run on the analysed program.
    out = []
    for args in _widen_base(spec)[::CONTAINER_STEP]:
        for i, x in enumerate(args):
            if type(x) is list and _int_items(x):
                out += [(i, (*args[:i], y, *args[i + 1 :])) for y in (tuple(x), range(len(x)))]
    return out


def _flat_lists(spec) -> dict[int, list[list]]:
    """Argument position -> every flat int list the spec's cases hold there."""
    ex, rd = spec.cases()
    out: dict[int, list[list]] = {}
    for args, _expected in ex + rd:
        for i, x in enumerate(args):
            if type(x) is list and _int_items(x):
                out.setdefault(i, []).append(x)
    return out


def sorted_args(spec) -> set[int]:
    """Argument positions whose flat int lists are non-decreasing in every case:
    merge_two_sorted_lists -> {0, 1}. A user's insertion merge or linear search is
    defined on unsorted lists too, where the replacement was never compared."""
    return {
        i
        for i, lists in _flat_lists(spec).items()
        if any(len(xs) > 1 for xs in lists) and all(xs == sorted(xs) for xs in lists)
    }


def item_floors(spec) -> dict[int, int]:
    """Argument position -> the smallest item its flat int lists hold in any case,
    when that is >= 0: trapping_rain_water -> {0: 0}. Like scalar_floors, but many
    rewrites agree below it (duplicate): analysis.below_floor_differs decides."""
    lows = {
        i: min((x for xs in lists for x in xs), default=-1)
        for i, lists in _flat_lists(spec).items()
    }
    return {i: low for i, low in lows.items() if low >= 0}


def distinct_args(spec) -> set[int]:
    """Argument positions whose flat int lists never repeat an item in any case:
    missing_number -> {0}. analysis._list_facts guards it if a rewrite needs it."""
    return {
        i
        for i, lists in _flat_lists(spec).items()
        if any(len(xs) > 1 for xs in lists) and all(len(set(xs)) == len(xs) for xs in lists)
    }


def item_margins(spec) -> dict[int, int]:
    """Argument position -> the largest `max(xs) - len(xs)` in any case, when that
    is <= 0: missing_number -> {0: 0} (items 0..n), a permutation -> {0: -1}."""
    margins = {
        i: max((max(xs) - len(xs) for xs in lists if xs), default=1)
        for i, lists in _flat_lists(spec).items()
        if any(len(xs) > 1 for xs in lists)
    }
    return {i: margin for i, margin in margins.items() if margin <= 0}


def _edited_cases(spec, i: int, edits) -> list[tuple]:
    """The widen base with argument i, a non-empty flat int list, replaced by each
    of edits(list). One fact at a time: a sorted argument stays sorted."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    is_sorted = i in sorted_args(spec)
    out = []
    for args in _widen_base(spec):
        xs = args[i] if i < len(args) else None
        if type(xs) is not list or not xs or not _int_items(xs):
            continue
        out += [(*args[:i], sorted(new) if is_sorted else new, *args[i + 1 :]) for new in edits(xs)]
    return out


def _with_item(xs: list, value: int) -> list[list]:
    """xs with its first, middle and last item set to value: [0, 2] -> [9, 2], [0, 9]."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    spots = sorted({0, len(xs) // 2, len(xs) - 1})
    return [[*xs[:j], value, *xs[j + 1 :]] for j in spots]


def below_floor_cases(spec, i: int, floor: int) -> list[tuple]:
    """Items of argument i moved below `floor`, all or one of them:
    [0, 2] -> [-1, -3], [-1, 2], [0, -1]."""
    return _edited_cases(
        spec, i, lambda xs: [[2 * floor - 1 - x for x in xs], *_with_item(xs, floor - 1)]
    )


def repeated_cases(spec, i: int) -> list[tuple]:
    """An item of argument i repeated, in place of another or after the last:
    [0, 2] -> [2, 2], [0, 0], [0, 2, 0]."""
    return _edited_cases(spec, i, lambda xs: [[xs[-1], *xs[1:]], [*xs[:-1], xs[0]], [*xs, xs[0]]])


def above_margin_cases(spec, i: int, margin: int) -> list[tuple]:
    """One item of argument i just above len + margin: [0, 2] -> [3, 2], [0, 3]."""
    return _edited_cases(spec, i, lambda xs: _with_item(xs, len(xs) + margin + 1))


HALF = 0.5


def widened_cases(spec) -> list[tuple[Widening, tuple]]:
    """(kind, args) for the spec's widen base (exhaustive, then random), per kind."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    # a target is of the items' type, a window size stays an int: each case tries one of
    # the two, drawn at random, since k often alternates from case to case
    rng = random.Random(0)
    base = [
        (args, items if any(items) and rng.random() < HALF else found)
        for args, found in _shaped_base(spec)
        for items in [[None if s is ArgShape.SCALAR else s for s in found]]
    ]
    out = []
    for kind in Widening:
        for args, found in base:
            wide = _widen_shaped(args, found, kind)
            if wide is not None:
                out.append((kind, wide))
    return out


def oracle_nearest(a):
    # r_i = max{ j < i : a_j < a_i }, or -1 if no such j
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [max((j for j in range(i) if a[j] < a[i]), default=-1) for i in range(len(a))]


def oracle_window(a, k):
    # maximum of every length-k window a[i..i+k-1]; empty when k > len(a)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [max(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_histogram(h):
    # max over intervals [i, j] of min(h[i..j]) * (j - i + 1); 0 for empty input
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (min(h[i : j + 1]) * (j - i + 1) for i in range(len(h)) for j in range(i, len(h))),
        default=0,
    )


def oracle_duplicate(a):
    # exists i < j with a[i] == a[j]  (Python ==, so NaN != NaN, 1 == True)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return any(a[i] == a[j] for i in range(len(a)) for j in range(i + 1, len(a)))


def oracle_two_sum(a, t):
    # lexicographically first (i, j), i < j, with a[i] + a[j] == t; None if none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    pairs = ((i, j) for i in range(len(a)) for j in range(i + 1, len(a)))
    return next(((i, j) for i, j in pairs if a[i] + a[j] == t), None)


def oracle_unique(a):
    # a[i] for every i with no j < i where a[j] is a[i] or a[j] == a[i] (list `in`)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [a[i] for i in range(len(a)) if not any(a[j] is a[i] or a[j] == a[i] for j in range(i))]


def oracle_repeated_item(a):
    # exists i < j where a[i] is a[j] or a[i] == a[j] (list `in`): unlike
    # `duplicate`, a shared NaN object is a repeat
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return any(a[i] is a[j] or a[i] == a[j] for j in range(len(a)) for i in range(j))


def oracle_filter_notin(a, b):
    # a[i] for every i with no j where b[j] is a[i] or b[j] == a[i] (list `not in`)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x for x in a if not any(y is x or y == x for y in b)]


def oracle_remove_occurrences(a, b):
    # copy of a with one occurrence removed per item of b, in b's order, matching
    # list membership (`is`, then ==), keeping a's order: ([1, 1, 2], [1]) is [1, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = list(a)
    for x in b:
        for i, y in enumerate(out):
            if y is x or y == x:
                out.pop(i)
                break
    return out


def oracle_unique_intersection(a, b):
    # first occurrences in a (list `in`: `is` or ==) that also have an equal item in b
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [
        a[i]
        for i in range(len(a))
        if not any(a[j] is a[i] or a[j] == a[i] for j in range(i))
        and any(y is a[i] or y == a[i] for y in b)
    ]


def oracle_concat_reversed(chunks):
    # x_n ++ ... ++ x_2 ++ x_1: chunks last to first, items inside a chunk keep their order
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [item for chunk in reversed(chunks) for item in chunk]


def oracle_drain(a):
    # ((0 + a[0]) + a[1]) + ...: front to back, so float rounding order is fixed
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return functools.reduce(operator.add, a, 0)


def oracle_window_sum(a, k):
    # sum() of every length-k window a[i..i+k-1]; empty when k > len(a)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_weighted_window_sum(a, k):
    # weights 1..k over every length-k window: [1, 2, 3], k = 2 -> [1+4, 2+6]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum((j + 1) * a[i + j] for j in range(k)) for i in range(len(a) - k + 1)]


def oracle_interleave(a):
    # Positions p, r are linked when a[p] == a[r]; p and q are linked when their
    # labels interleave: p < q < r < s with a[p] == a[r] and a[q] == a[s]
    # (e.g. [0, 1, 0, 1]). Each position maps to the smallest position of its
    # component. Bader, Moret, Yan (2001): overlap-graph components.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    comp = list(range(n))

    def join(x, y):
        lo, hi = sorted((comp[x], comp[y]))
        for z in range(n):
            if comp[z] == hi:
                comp[z] = lo

    for p, r in itertools.combinations(range(n), 2):
        if a[p] == a[r]:
            join(p, r)
    for p, q, r, s in itertools.combinations(range(n), 4):
        if a[p] == a[r] and a[q] == a[s]:
            join(p, q)
    return comp


def oracle_sliding_window_min(a, k):
    # minimum of every length-k window a[i..i+k-1]; empty when k > len(a)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [min(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_merge_two_sorted_lists(a, b):
    # every element of a and b, in sorted order
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sorted(a + b)


def oracle_prefix_max(a):
    # max(a[0..i]) for every i
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [max(a[: i + 1]) for i in range(len(a))]


def _on_one_line(points):
    """Is there a, b with y == a*x + b for every point (brute force over pairs)?"""
    # quadfix false positive: an oracle helper: it checks the fixed, small
    # prefix the oracle builds, never runs on the analysed program.
    x0 = points[0][0]
    first = next((k for k in range(len(points)) if points[k][0] != x0), None)
    if first is None:  # all x equal: one affine line only if all y equal
        return all(y == points[0][1] for _, y in points)
    a = Fraction(points[first][1] - points[0][1], points[first][0] - x0)
    b = points[0][1] - a * x0
    return all(a * x + b == y for x, y in points)


def oracle_affine_prefix(xs, ys):
    # last index of the longest prefix of (xs[i], ys[i]) on one affine line,
    # y = a*x + b (a vertical pair is not affine); -1 when empty
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    points = list(zip(xs, ys, strict=False))
    end = -1
    for k in range(len(points)):
        if not _on_one_line(points[: k + 1]):
            break
        end = k
    return end


def oracle_majority_vote(a):
    # the element occurring more than n/2 times, or None
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return next((x for x in a if a.count(x) > len(a) // 2), None)


def oracle_cycle_detection(a):
    # start of the cycle in the functional graph i -> a[i]; -1 if it ends
    # (including the empty input, where the walk has no node to start from)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    if n == 0:
        return -1
    seen = set()
    x = 0
    while 0 <= x < n:
        if x in seen:
            return x
        seen.add(x)
        x = a[x]
    return -1


def oracle_comparison_sort(a):
    # a sorted copy under the items' own `<`: ints, floats, str, tuples
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sorted(a)


def oracle_sort_by_key(rows, k):
    # rows sorted by row[k], stable: rows with equal keys keep their order
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sorted(rows, key=lambda r: r[k])


def oracle_order_rows(rows, keys):
    # rows (dicts) sorted stably by each (column, descending) key, least
    # significant first; rows whose value is None (or missing) sort last in
    # either direction
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = [dict(r) for r in rows]
    for column, descending in reversed(list(keys)):
        present = [r for r in out if r.get(column) is not None]
        absent = [r for r in out if r.get(column) is None]
        present.sort(
            key=lambda r: int(r[column]) if isinstance(r[column], bool) else r[column],
            reverse=bool(descending),
        )
        out = present + absent
    return out


def oracle_group_rows(rows, columns):
    # one row per distinct tuple of `columns` values, in first-appearance order,
    # carrying those columns and "count": the number of grouped rows
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    groups: dict[tuple, dict] = {}
    for row in rows:
        key = tuple(row[c] for c in columns)
        if key not in groups:
            groups[key] = {c: row[c] for c in columns} | {"count": 0}
        groups[key]["count"] += 1
    return list(groups.values())


def oracle_counting_sort(a):
    # a sorted copy of ints; other items raise, as counting by index does
    # (["a"] -> TypeError): this keeps it apart from comparison_sort
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if any(x.__class__ not in (int, bool) for x in a):
        raise TypeError("counting sort indexes by int")
    return sorted(a)


def oracle_next_greater_element(a):
    # for each i, the value a[j] of the smallest j > i with a[j] > a[i]; -1 if none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return [next((a[j] for j in range(i + 1, n) if a[j] > a[i]), -1) for i in range(n)]


def oracle_levenshtein(a, b) -> int:
    """Edit distance (insert, delete, substitute; cost 1), by the classic DP."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(
                prev[i] + 1,  # deletion
                curr[i - 1] + 1,  # insertion
                prev[i - 1] + cost,
            )  # substitution
        prev, curr = curr, prev
    return prev[n]


# Kept for API compatibility: one problem, one oracle (oracle_levenshtein).
def oracle_levenshtein_dp(a: bytes, b: bytes) -> int:
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return oracle_levenshtein(a, b)


def oracle_levenshtein_myers(a: bytes, b: bytes) -> int:
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return oracle_levenshtein(a, b)


def oracle_levenshtein_numpy(a: bytes, b: bytes) -> int:
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return oracle_levenshtein(a, b)


def oracle_hamming_distance(a: bytes, b: bytes) -> int:
    """Number of positions where equal-length sequences differ."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if len(a) != len(b):
        raise ValueError("length mismatch")
    return sum(x != y for x, y in zip(a, b, strict=True))


def _ascii_buffer(rng, n: int, with_high_byte: bool) -> bytes:
    """n ASCII bytes; with_high_byte puts one non-ASCII byte at a random position."""
    data = bytearray(rng.randrange(ASCII_LIMIT) for _ in range(n))
    if with_high_byte and n:
        data[rng.randrange(n)] = rng.randrange(ASCII_LIMIT, 256)
    return bytes(data)


def oracle_ascii_valid(data: bytes) -> bool:
    """Strict US-ASCII: every byte has its high bit clear (below 0x80)."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return all(b < ASCII_LIMIT for b in data)


MTF_ALPHABET = 256  # move-to-front over every byte value: list(range(256))


def oracle_mtf(r) -> bytes:
    """Move-to-front encoding: for each byte, its index in the alphabet (front
    first), then move it to the front. Front-to-back, from the definition."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    alpha = list(range(MTF_ALPHABET))
    out = bytearray()
    for b in r:
        i = alpha.index(b)
        out.append(i)
        del alpha[i]
        alpha.insert(0, b)
    return bytes(out)


def oracle_unmtf(r) -> bytes:
    """Inverse of move-to-front: for each index, the byte there (front first),
    then move it to the front. Any index >= 256 raises IndexError."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    alpha = list(range(MTF_ALPHABET))
    out = bytearray()
    for i in r:
        b = alpha.pop(i)
        out.append(b)
        alpha.insert(0, b)
    return bytes(out)


def oracle_levenshtein_coarse(a, b) -> int:
    """Number of 64-element blocks that differ, over the longer input.

    A coarse diff for inputs too long for the DP table: block i compares
    a[64 i : 64 (i + 1)] with b[64 i : 64 (i + 1)]; a missing block is empty.
    """
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = max(len(a), len(b))
    return sum(
        1 for s in range(0, n, COARSE_BLOCK) if a[s : s + COARSE_BLOCK] != b[s : s + COARSE_BLOCK]
    )


def oracle_levenshtein_similarity(a: bytes, b: bytes) -> float:
    """Normalised similarity 1 − dist/max_len."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if not a and not b:
        return 1.0
    dist = oracle_levenshtein(a, b)
    max_len = max(len(a), len(b))
    return 1.0 - dist / max_len if max_len > 0 else 1.0


@functools.cache
def reversal_table(n: int) -> dict[tuple, int]:
    """Breadth-first distances from the identity over every signed reversal."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    start = tuple(range(1, n + 1))
    dist = {start: 0}
    queue = [start]
    for p in queue:
        r = tuple(-x for x in reversed(p))  # r[n-1-j : n-i] is p[i..j] reversed, negated
        for i in range(n):
            for j in range(i, n):
                q = p[:i] + r[n - 1 - j : n - i] + p[j + 1 :]
                if q not in dist:
                    dist[q] = dist[p] + 1
                    queue.append(q)
    return dist


def oracle_reversal_distance(p):
    # fewest reversals (each flips the signs of its span) taking p to +1..+n
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return reversal_table(len(p))[tuple(p)]


def oracle_edge_components(edges):
    # seeds i, j are linked when they share an edge (list `in`); each seed maps
    # to the smallest seed of its component. [[1], [1, 2], [2]] -> [0, 0, 0]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(edges)
    comp = list(range(n))
    for i, j in itertools.combinations(range(n), 2):
        if any(e in edges[j] for e in edges[i]):
            lo, hi = sorted((comp[i], comp[j]))
            comp = [lo if c == hi else c for c in comp]
    return comp


def oracle_tree_distance_sums(parents):
    # per node, the sum of path lengths to every node of the tree
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def path(i):
        out = [i]
        while parents[out[-1]] >= 0:
            out.append(parents[out[-1]])
            if len(out) > len(parents):  # e.g. [0]: a cycle, not a tree
                raise ValueError("parent cycle")
        return out

    def dist(i, j):
        pi, pj = path(i), path(j)
        top = next(x for x in pi if x in pj)
        return pi.index(top) + pj.index(top)

    return [sum(dist(i, j) for j in range(len(parents))) for i in range(len(parents))]


def oracle_paint_spans(spans):
    # byte b goes to the first span (off, size) with off <= b < off + size; -1 if none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    end = max((o + s for o, s in spans), default=0)
    return [next((j for j, (o, s) in enumerate(spans) if o <= b < o + s), -1) for b in range(end)]


def oracle_overlap_count(windows):
    # per window [s, s + w), how many other windows share at least one point
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [
        sum(1 for j, (t, v) in enumerate(windows) if j != i and max(s, t) < min(s + w, t + v))
        for i, (s, w) in enumerate(windows)
    ]


def oracle_subtree_shapes(parents, labels):
    # shape(i) = (labels[i], shapes of i's children in index order); per node,
    # the smallest node with the same shape
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(parents)

    def shape(i):
        return (labels[i], tuple(shape(c) for c in range(i + 1, n) if parents[c] == i))

    every = [shape(i) for i in range(n)]
    return [every.index(s) for s in every]


def oracle_centered(a):
    # each element minus the mean of all of them
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x - sum(a) / len(a) for x in a]


def oracle_pareto_front(points):
    # indices of points (x, y) that no other point dominates (>= in both, > in one)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [
        i
        for i, (x, y) in enumerate(points)
        if not any(u >= x and v >= y and (u > x or v > y) for u, v in points)
    ]


def oracle_tri_pairs(n):
    # |{(k, j) : 0 <= k <= j < n}| = C(n + 1, 2): pairs with repetition from
    # max(n, 0) values; 0 when n <= 0, where range(n) is empty
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return math.comb(max(n, 0) + 1, 2)


def oracle_tri_pairs_incl(n):
    # |{(k, j) : 0 <= k <= j <= n}| = C(n + 2, 2): pairs with repetition from
    # max(n + 1, 0) values; 0 when n < 0, where range(n + 1) is empty
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return math.comb(max(n + 1, 0) + 1, 2)


def oracle_prefix_sums(a):
    # sum() of every prefix a[0..i]: the running total, float rounding included
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(a[: i + 1]) for i in range(len(a))]


def oracle_suffix_max(a):
    # maximum of every suffix a[i..n-1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [max(a[i:]) for i in range(len(a))]


def oracle_prefix_min(a):
    # minimum of every prefix a[0..i]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [min(a[: i + 1]) for i in range(len(a))]


def oracle_filter_in(a, b):
    # a[i] for every i with some j where b[j] is a[i] or b[j] == a[i] (list `in`)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x for x in a if any(y is x or y == x for y in b)]


def oracle_subset_check(a, b):
    # every a[i] has some j with b[j] is a[i] or b[j] == a[i] (list `in`)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return all(any(y is x or y == x for y in b) for x in a)


def oracle_count_each(a):
    # for every i, the number of j with a[j] is a[i] or a[j] == a[i] (list.count)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(1 for y in a if y is x or y == x) for x in a]


def oracle_normalized(a):
    # each element divided by the sum of all of them; ZeroDivisionError on a zero sum
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x / sum(a) for x in a]


def oracle_min_shifted(a):
    # each element minus the minimum of all of them
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x - min(a) for x in a]


def oracle_max_scaled(a):
    # each element divided by the maximum of all of them; ZeroDivisionError on a zero max
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x / max(a) for x in a]


def oracle_single_sum(n, g, f):
    # sum of f(k, j) over the staircase region 0 <= k < n, k <= j < g(k);
    # a row with g(k) <= k holds no terms, and n <= 0 is empty
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(f(k, j) for k in range(n) for j in range(k, g(k)))


def oracle_convolution(n, M, f, g):
    # sum of f(n - m) * g(m) over the window -M <= m <= M; empty (0) when M < 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(f(n - m) * g(m) for m in range(-M, M + 1))


def oracle_convolution_delta(n, M, f, g):
    # (f * g)(n + 1) - (f * g)(n) over the same window, as two separate sums
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    upper = sum(f(n + 1 - m) * g(m) for m in range(-M, M + 1))
    lower = sum(f(n - m) * g(m) for m in range(-M, M + 1))
    return upper - lower


def conv_ramp(k):
    # f or g: the identity, k
    return k


def conv_shift(k):
    # f or g: k + 1, nonzero at 0
    return k + 1


def conv_square(k):
    # f or g: k * k + 1, even and positive
    return k * k + 1


def conv_signed(k):
    # f or g: alternating sign by parity, neither odd nor even
    return -k if k % 2 else k + 2


CONV_F = (conv_ramp, conv_square, conv_signed)
CONV_G = (conv_shift, conv_square, conv_signed)


def stair_empty(k):
    # g: every row is empty, g(k) = k
    return k


def stair_unit(k):
    # g: every row holds exactly one term, the diagonal
    return k + 1


def stair_wide(k):
    # g: the row at k is as wide as the index itself, g(k) = 2k + 1
    return 2 * k + 1


def stair_gapped(k):
    # g: every third row is empty, the others hold three terms
    return k if k % 3 == 0 else k + 3


def stair_chaotic(k):
    # g: non-monotone, rows above and below the diagonal
    return (7 * k + 3) % 5 + (k % 2) * 6 - 1


G_ROWS = (stair_empty, stair_unit, stair_wide, stair_gapped, stair_chaotic)


def term_count(k, j):
    # f: count the pairs, so g(k) = n degenerates to tri_pairs
    return 1


def term_offset(k, j):
    # f: how far the pair reaches past the diagonal
    return j - k


def term_weighted(k, j):
    # f: weights that differ on every pair
    return (k + 1) * (j + 2)


def term_signed(k, j):
    # f: negative terms, so the total can be negative
    return k - 2 * j


F_TERMS = (term_count, term_offset, term_weighted, term_signed)


def stair_from_bounds(bounds: tuple):
    """g that repeats a tuple of row bounds: k -> bounds[k % len(bounds)]."""

    def g(k):
        return bounds[k % len(bounds)]

    return g


def stair_worst(k):
    # g for growth: every row holds three terms, ~n terms with k growing
    return k + 3


def term_worst(k, j):
    # f for growth: cheap arithmetic, nonzero off the diagonal
    return (j - k) * (k + 1)


def fold_sum(xs):
    # ((0 + x0) + x1) + ...: the order of `total += x`; sum() compensates floats since 3.12
    return functools.reduce(operator.add, xs, 0)


def oracle_max_profit(a):
    # max(0, a[j] - a[i]) over i < j: the best single buy-then-sell, 0 when no trade gains
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max([0, *(a[j] - a[i] for i in range(len(a)) for j in range(i + 1, len(a)))])


def oracle_max_subarray(a):
    # largest sum of a non-empty contiguous run a[i:j]; 0 for the empty list
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (fold_sum(a[i:j]) for i in range(len(a)) for j in range(i + 1, len(a) + 1)), default=0
    )


def oracle_subarray_sum_k(a, k):
    # number of non-empty contiguous runs a[i:j] whose sum is k
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for i in range(len(a)) for j in range(i + 1, len(a) + 1) if fold_sum(a[i:j]) == k)


def oracle_pair_count_diff(a, k):
    # number of index pairs i < j with a[j] - a[i] == k
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for i in range(len(a)) for j in range(i + 1, len(a)) if a[j] - a[i] == k)


def oracle_longest_consecutive(a):
    # longest r such that x, x + 1, ..., x + r - 1 are all in a for some x in a; membership
    # as list `in` (`is` or ==), repeats count once, 0 for the empty list
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def present(v):
        return any(y is v or y == v for y in a)

    best = 0
    for x in a:
        run = 1
        while present(x + run):
            run += 1
        best = max(best, run)
    return best


def oracle_prepend_build(pieces):
    # x_n + ... + x_1: what `acc = c + acc` builds from "" (a str; other items raise)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return "".join(pieces[::-1])


def oracle_lis_length(a):
    # longest strictly increasing subsequence, by DP on the end index; 0 for the empty list.
    # Comparison is `<`: NaN extends nothing and is extended by nothing
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = []
    for i, x in enumerate(a):
        best.append(1 + max((best[j] for j in range(i) if a[j] < x), default=0))
    return max(best, default=0)


def oracle_count_inversions(a):
    # number of index pairs i < j with a[i] > a[j]; equal values and NaN never count
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for i in range(len(a)) for j in range(i + 1, len(a)) if a[i] > a[j])


def oracle_min_pair_diff(a):
    # smallest |a[j] - a[i]| over i < j; None when there is no pair
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return min(
        (abs(a[j] - a[i]) for i in range(len(a)) for j in range(i + 1, len(a))), default=None
    )


def oracle_z_array(s):
    # z[i] = longest prefix of s matching s[i:], the whole of s at i = 0 by convention 0:
    # "aabcaabxaa" -> [0, 1, 0, 0, 3, 1, 0, 0, 2, 1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = [0] * len(s)
    for i in range(1, len(s)):
        k = 0
        while i + k < len(s) and s[k] == s[i + k]:
            k += 1
        out[i] = k
    return out


def oracle_prefix_function(s):
    # pi[i] = length of the longest proper border of s[:i+1] (equal proper prefix
    # and suffix): "ababaca" -> [0, 0, 1, 2, 3, 0, 1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for i in range(len(s)):
        best = 0
        for k in range(1, i + 1):
            if s[:k] == s[i + 1 - k : i + 1]:
                best = k
        out.append(best)
    return out


def oracle_palindrome_radii(s):
    # d1[i] = number of odd palindromes centred at i (radius incl. centre);
    # d2[i] = number of even palindromes centred between i-1 and i:
    # "abba" -> ([1, 1, 1, 1], [0, 0, 2, 0]), "aaa" -> ([1, 2, 1], [0, 1, 1])
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(s)
    odd = [0] * n
    even = [0] * n
    for c in range(n):
        lo = hi = c
        while lo >= 0 and hi < n and s[lo] == s[hi]:
            odd[c] += 1
            lo -= 1
            hi += 1
        lo, hi = c - 1, c
        while lo >= 0 and hi < n and s[lo] == s[hi]:
            even[c] += 1
            lo -= 1
            hi += 1
    return (odd, even)


def oracle_lcs_length(a, b):
    # longest common subsequence length, by the two-row DP definition (row i
    # over b's prefix, column per a): ("abcde", "ace") -> 3 ("ac" in "abc" -> 2)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    prev = [0] * (len(a) + 1)
    for j in range(1, len(b) + 1):
        cur = [0] * (len(a) + 1)
        for i in range(1, len(a) + 1):
            if a[i - 1] == b[j - 1]:
                cur[i] = prev[i - 1] + 1
            else:
                cur[i] = max(prev[i], cur[i - 1])
        prev = cur
    return prev[len(a)]


def oracle_distinct_substrings(s):
    # number of distinct non-empty substrings, by enumeration of the set:
    # "aba" -> 5 ("a", "b", "ab", "ba", "aba")
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    seen = set()
    for i in range(len(s)):
        for j in range(i + 1, len(s) + 1):
            seen.add(s[i:j])
    return len(seen)


def oracle_minimax(t, is_max=True):
    # game-tree value under optimal play: [[1, 9], [2, 3]] -> max(min(1,9), min(2,3)) = 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if isinstance(t, int):
        return t
    values = [oracle_minimax(child, not is_max) for child in t]
    return max(values) if is_max else min(values)


def _game_trees(max_depth, values):
    # every tree of depth <= max_depth with 1-2 children per node: depth 2 over
    # 4 leaves is 624 trees, the bounded-exhaustive set for the tree specs
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    trees = list(values)
    for _ in range(max_depth):
        built = []
        for k in (1, 2):
            for combo in itertools.product(trees, repeat=k):
                built.append(list(combo))
        trees += built
    return trees


def _random_game_tree(rng, depth):
    # quadfix false positive: a spec input generator: the depth is a small constant and the
    # calls are the nodes of the tree it returns.
    if depth == 0 or rng.random() < 0.35:
        return rng.randint(-2, 3)
    return [_random_game_tree(rng, depth - 1) for _ in range(rng.randint(1, 3))]


def _ordered_game_tree(leaves, rng, best_first):
    # balanced binary tree with `leaves` leaves; the better child comes first
    # (or last) at every node, so pruning either bites or never does
    def rec(count, is_max):
        if count <= 1:
            return rng.randint(-3, 3)
        left = count // 2
        a = rec(left, not is_max)
        b = rec(count - left, not is_max)
        av = oracle_minimax(a, not is_max)
        bv = oracle_minimax(b, not is_max)
        kids = ([a, b] if av >= bv else [b, a]) if is_max else [a, b] if av <= bv else [b, a]
        return kids if best_first else kids[::-1]

    return rec(leaves, True)


def _sorted_game_tree(leaves):
    # balanced binary tree whose leaves ascend left to right (0..leaves-1),
    # children ordered worst-first at every node: plain alpha-beta visits
    # (nearly) every node, while ordering children by their first leaf is
    # exact here (first leaves are subtree minima, ranges are disjoint)
    values = iter(range(leaves))

    def rec(count, is_max):
        if count <= 1:
            return next(values, 0)
        left = count // 2
        a = rec(left, not is_max)
        b = rec(count - left, not is_max)
        av = oracle_minimax(a, not is_max)
        bv = oracle_minimax(b, not is_max)
        kids = ([a, b] if av >= bv else [b, a]) if is_max else [a, b] if av <= bv else [b, a]
        return kids[::-1]

    return rec(leaves, True)


def oracle_alpha_beta(t, alpha, beta):
    # fail-hard alpha-beta contract: the game-tree value clamped to [alpha, beta]:
    # ([5, [1, 2], 3], 0, 3) -> clamp(5, 0, 3) = 3
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(alpha, min(beta, oracle_minimax(t)))


def oracle_expectiminimax(t, is_max=True):
    # expectiminimax value: chance nodes take the probability-weighted average
    # of their children; integer weights are normalized by the sum of all weights.
    # root maximises, levels alternate min/max/chance, chance nodes pass the
    # is_max parity through unchanged.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if isinstance(t, int):
        return t
    if isinstance(t, tuple):
        total = sum(w for w, _ in t)
        return sum(Fraction(w) * oracle_expectiminimax(c, is_max) for w, c in t) / total
    values = [oracle_expectiminimax(c, not is_max) for c in t]
    return max(values) if is_max else min(values)


def _exp_trees(max_depth, leaves):
    # every expectiminimax tree of depth <= max_depth from the leaf values:
    # an int leaf, a list of 1-2 children (max/min layer), or a chance tuple
    # ((w1, c1), (w2, c2)) with weights 1..2. Depth 2 over 4 leaves is a few
    # hundred trees, the bounded-exhaustive set for the spec.
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    trees = list(leaves)
    for _ in range(max_depth):
        built = []
        for k in (1, 2):
            for combo in itertools.product(trees, repeat=k):
                built.append(list(combo))
                for wcombo in itertools.product((1, 2), repeat=k):
                    built.append(tuple(zip(wcombo, combo, strict=True)))
        trees += built
    return trees


def _random_exp_tree(rng, depth, top=3):
    # quadfix false positive: a spec input generator: the depth is a small constant and the
    # calls are the nodes of the tree it returns.
    # small random expectiminimax tree: leaves in [-top, top], list/chance nodes
    # with 1-2 children (chance weights 1..3)
    if depth == 0 or rng.random() < 0.35:
        return rng.randint(-top, top)
    if rng.random() < 0.45:
        return tuple(
            (rng.randint(1, 3), _random_exp_tree(rng, depth - 1, top))
            for _ in range(rng.randint(1, 2))
        )
    return [_random_exp_tree(rng, depth - 1, top) for _ in range(rng.randint(1, 2))]


def _worst_exp_tree(leaves, rng):
    # balanced binary tree with `leaves` leaves; chance nodes only in the
    # deepest 2 levels; list children ordered best-first by expectiminimax
    # value, so *-minimax bound pruning bites at every level
    depth = max(1, round(math.log2(max(2, leaves))))

    def rec_list(count, is_max, d):
        if count <= 1:
            return rng.randint(-3, 3)
        left = count // 2
        a = rec_chance(left, not is_max, d + 1)
        b = rec_chance(count - left, not is_max, d + 1)
        av = oracle_expectiminimax(a, not is_max)
        bv = oracle_expectiminimax(b, not is_max)
        kids = ([a, b] if av >= bv else [b, a]) if is_max else [a, b] if av <= bv else [b, a]
        return kids

    def rec_chance(count, is_max, d):
        if count <= 1:
            return rng.randint(-3, 3)
        if depth - d > 2:
            return rec_list(count, is_max, d)
        if (count + d) % 3 == 0:
            return rec_list(count, is_max, d)
        parts = [count // 2, count - count // 2]
        return tuple((1 + (i % 2), rec_list(p, is_max, d + 1)) for i, p in enumerate(parts))

    return rec_list(leaves, True, 0)


def _alpha_beta_cases():
    # bounded-exhaustive: every small tree crossed with windows that cut below,
    # inside and above the value (alpha <= beta throughout)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    windows = [(-2, -1), (-1, 0), (-1, 2), (0, 0), (0, 1), (0, 3), (1, 2), (2, 2)]
    for t in _game_trees(2, (-1, 0, 1)):
        for alpha, beta in windows:
            yield (t, alpha, beta)


def _random_alpha_beta_cases(rng):
    # quadfix false positive: a spec input generator: the trees have a constant depth.
    cases = []
    for _ in range(300):
        alpha = rng.randint(-3, 2)
        cases.append((_random_game_tree(rng, 5), alpha, alpha + rng.randint(0, 5)))
    return cases


def oracle_substring_all(text, pat):
    # every start i with text[i:i + len(pat)] == pat, overlapping ones included (str.find
    # convention: the empty pattern matches at every position 0..len(text))
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [i for i in range(len(text) - len(pat) + 1) if text[i : i + len(pat)] == pat]


def oracle_longest_palindrome(s):
    # length of the longest substring equal to its reverse; 0 for ""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (j - i for i in range(len(s)) for j in range(i + 1, len(s) + 1) if s[i:j] == s[i:j][::-1]),
        default=0,
    )


def oracle_ncr(n, r):
    # C(n, r) from Pascal's rule, defined for 0 <= r <= n: C(4, 2) = 6
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    row = [1]
    for _ in range(n):
        row = [1, *(row[i] + row[i + 1] for i in range(len(row) - 1)), 1]
    return row[r]


def oracle_factorial(n):
    # n! from n! = n * (n - 1)!, 0! = 1: 5! = 120
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    table = [1]
    for k in range(1, n + 1):
        table.append(k * table[-1])
    return table[n]


def oracle_fibonacci(n):
    # F(0) = 0, F(1) = 1, F(k) = F(k-1) + F(k-2): the table built from the recurrence
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    table = [0, 1]
    for k in range(2, n + 1):
        table.append(table[k - 1] + table[k - 2])
    return table[n]


def oracle_primes_upto(n):
    # p is prime iff it has exactly two divisors in 1..p: primes up to 10 are [2, 3, 5, 7]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [p for p in range(2, n + 1) if sum(p % d == 0 for d in range(1, p + 1)) == 2]


def oracle_euler_quadratic_primes(m):
    # over a, b in [-l, l): the pair whose n^2 + a*n + b is prime for n = 0..k-1 with k largest
    # (first pair in a-major order on ties); (0, 0, 0) when no pair gives even one prime
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def prime(x):
        return x >= 2 and all(x % d for d in range(2, math.isqrt(x) + 1))

    best = (0, 0, 0)
    for a in range(-m, m):
        for b in range(-m, m):
            k = 0
            while prime(k * k + a * k + b):
                k += 1
            if k > best[0]:
                best = (k, a, b)
    return best


def oracle_integer_period(xs):
    # smallest p in 1..n-1 with xs[j] == xs[j + p] for every valid j (a partial last cycle is allowed);
    # None when no such p exists (including lists shorter than 2)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(xs)
    for p in range(1, n):
        if all(xs[j] == xs[j + p] for j in range(n - p)):
            return p
    return None


def oracle_transitive_closure(graph):
    # reach[i][j] = 1 iff a path of >= 1 edges leads i -> j: a lone node without a self loop reaches nothing
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(graph)
    out = []
    for source in range(n):
        seen = set()
        stack = [j for j in range(n) if graph[source][j]]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            stack.extend(j for j in range(n) if graph[v][j])
        out.append([1 if j in seen else 0 for j in range(n)])
    return out


def oracle_floyd_warshall(dist):
    # shortest path lengths, by Bellman-Ford from each source: n relaxation rounds suffice
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(dist)
    out = []
    for source in range(n):
        best = [math.inf] * n
        best[source] = 0
        for _ in range(n):
            for u in range(n):
                for v in range(n):
                    if best[u] + dist[u][v] < best[v]:
                        best[v] = best[u] + dist[u][v]
        out.append(best)
    return out


def oracle_matrix_multiply(a, b):
    # C[i][j] = sum over k of A[i][k] * B[k][j]: [[1, 2], [3, 4]] squared is [[7, 10], [15, 22]]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def oracle_gcd(a, b):
    # the largest d dividing both, for a, b >= 1: gcd(12, 18) = 6
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(d for d in range(1, min(a, b) + 1) if a % d == 0 and b % d == 0)


def oracle_mult(x, y):
    # x added y times, for y >= 0: 3 * 4 = 3 + 3 + 3 + 3
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(x for _ in range(y))


def oracle_powmod(base, exponent, modulus):
    # base multiplied exponent times, reduced at every step, for exponent >= 0 and modulus >= 1:
    # 3^4 mod 5 = 1; 1 % modulus makes any exponent mod 1 give 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    result = 1 % modulus
    for _ in range(exponent):
        result = result * base % modulus
    return result


def oracle_mulmod(a, b, m):
    # a added b times, reduced at every step, for b >= 0 and m >= 1: 3 * 4 mod 5 = 2; b = 0 gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    result = 0
    for _ in range(b):
        result = (result + a) % m
    return result


def oracle_tree_eval(leaves, tables):
    # value of the root of a full binary tree in heap order (node i has children 2i+1 and 2i+2;
    # the last len(leaves) nodes are the leaves): a node is tables[i][left][right]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    internal = len(tables)

    def value(i):
        if i >= internal:
            return leaves[i - internal]
        return tables[i][value(2 * i + 1)][value(2 * i + 2)]

    return value(0)


def oracle_clean_interpolation_sum(coeffs, x, tau, p):
    # p(x) mod P for the polynomial sum(coeffs[k] * x^k), P an odd prime and len(coeffs) < P: the
    # value that minus the sum of p(w^j * tau + x) over j = 1..P-1 recovers whatever tau is
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(c * pow(x, k, p) for k, c in enumerate(coeffs)) % p


def oracle_clean_product_roots(xs, taus, p):
    # prod(x) mod P for two value lists of equal length (fewer than P - 1 of them, P an odd
    # prime): the value that minus the sum of prod_i(w^j * tau_i + x_i) over j = 1..P-1
    # recovers whatever the junk values taus are
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    total = 1
    for x in xs:
        total = total * x % p
    return total


def oracle_daily_temperatures(a):
    # for each i, how many days until a strictly greater value; 0 if none: [2, 1, 3] gives [2, 1, 0]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return [next((j - i for j in range(i + 1, n) if a[j] > a[i]), 0) for i in range(n)]


def oracle_valid_parentheses(s):
    # delete adjacent matched pairs `()`, `[]`, `{}` until none is left: valid iff nothing remains
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    while True:
        shorter = s.replace("()", "").replace("[]", "").replace("{}", "")
        if shorter == s:
            return s == ""
        s = shorter


def oracle_first_missing_positive(a):
    # smallest integer >= 1 that is not an item of a (list membership): [3, 1, 2] gives 4
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    k = 1
    while any(x is k or x == k for x in a):
        k += 1
    return k


def oracle_first_unique(a):
    # index of the first item that occurs exactly once in a (list equality); -1 if none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return next((i for i, x in enumerate(a) if sum(1 for y in a if y is x or y == x) == 1), -1)


def oracle_move_zeroes(a):
    # items that are not 0 keep their order, then the items equal to 0 (0, False, 0.0) in order
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [x for x in a if x != 0] + [x for x in a if x == 0]


def oracle_min_subarray_len(a, t):
    # length of the shortest contiguous non-empty run of a summing to at least t; 0 if none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return min(
        (j - i for i in range(len(a)) for j in range(i + 1, len(a) + 1) if sum(a[i:j]) >= t),
        default=0,
    )


def oracle_sub_mod(a, n):
    # the r in 0..a-1 with a | (n - r), for a >= 1 and n >= 0: 10 mod 3 = 1
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return next(r for r in range(a) if (n - r) % a == 0)


def oracle_sub_divmod(d, n):
    # the (q, r) with n == q * d + r and 0 <= r < d, for d >= 1 and n >= 0: (3, 10) -> (3, 1)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return next((q, n - q * d) for q in range(n + 1) if 0 <= n - q * d < d)


def oracle_legendre(p, q):
    # 0 when q divides p, 1 when p is a square modulo q, else -1: (2 | 7) = 1 since 3^2 = 9 = 2 mod 7
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    squares = {x * x % q for x in range(q)}
    return 0 if p % q == 0 else 1 if p % q in squares else -1


def oracle_prime_factors(n):
    # smallest divisor >= 2 taken out repeatedly, for n >= 2: 12 -> [2, 2, 3]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    while n > 1:
        d = next(d for d in range(2, n + 1) if n % d == 0)
        out.append(d)
        n //= d
    return out


def prime_upto(n):
    """The largest prime <= n (3 when n < 3)."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return next(
        q for q in range(max(n, 3), 2, -1) if all(q % d for d in range(2, math.isqrt(q) + 1))
    )


def legendre_worst(n):
    """(p, q) at size n: q the largest prime <= n, p its smallest non-residue, so a scan of 0..q-1 never stops early."""
    q = prime_upto(n)
    squares = {x * x % q for x in range(q)}
    return next(p for p in range(2, q) if p not in squares), q


def oracle_pow10(x, p):
    # x with p - 1 zeros appended in decimal, for p >= 1; x for p <= 1: (7, 3) -> 700
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return int(str(x) + "0" * (p - 1))


def oracle_tchoukaillon(n):
    # OEIS A382454: number of solutions winning the Tchoukaillon game with n
    # seeds and 2n pits. Closed form a(n) = A008302(2n + 1, n), where A008302
    # is the triangle of Mahonian numbers: M(N, K) = number of permutations
    # of {1..N} with exactly K inversions. Computed from the recurrence
    # M(N, K) = sum_{j=0..N-1} M(N - 1, K - j), with M(0, 0) = 1 and
    # M(0, K) = 0 for K > 0. First terms: 1, 2, 9, 49, 285, 1717, 10569, ...
    # Independent of the tchoukaillon_loop library impl, which is the OEIS Python code.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if n < 0:
        raise ValueError("tchoukaillon is defined for n >= 0")
    if n == 0:
        return 1
    big_n = 2 * n + 1
    target = n
    # Row 0: M(0, 0) = 1; M(0, k) = 0 for k > 0. Keep only 0..target.
    row = [1] + [0] * target
    for length in range(1, big_n + 1):
        # M(length, k) = sum_{j=max(0, k-(length-1))..k} row_prev[j]
        # window of width `length` ending at k. Build via prefix sums.
        pre = [0]
        for v in row:
            pre.append(pre[-1] + v)
        new_row = [0] * (target + 1)
        for k in range(target + 1):
            lo = max(0, k - (length - 1))
            new_row[k] = pre[k + 1] - pre[lo]
        row = new_row
    return row[target]


def square_matrices(alphabet: tuple, n: int) -> list[list]:
    """Every n x n matrix over the alphabet."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cells = itertools.product(alphabet, repeat=n * n)
    return [[list(c[i * n : (i + 1) * n]) for i in range(n)] for c in cells]


def zero_diagonal_dists(weights: tuple, n: int) -> list[list]:
    """Every n x n distance matrix with a zero diagonal and off-diagonal entries from weights."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    offdiag = [(i, j) for i in range(n) for j in range(n) if i != j]
    out = []
    for values in itertools.product(weights, repeat=len(offdiag)):
        m = [[0] * n for _ in range(n)]
        for (i, j), v in zip(offdiag, values, strict=True):
            m[i][j] = v
        out.append(m)
    return out


def random_graph(n, rng, density=0.3):
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [[1 if rng.random() < density else 0 for _ in range(n)] for _ in range(n)]


def cycle_with_chords(n, rng):
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        [1 if j == (i + 1) % n or rng.random() < 0.2 else 0 for j in range(n)] for i in range(n)
    ]


def random_dist(n, rng):
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        [0 if i == j else (rng.randint(1, 9) if rng.random() < 0.5 else math.inf) for j in range(n)]
        for i in range(n)
    ]


def random_matrix(n, rng):
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [[rng.randint(-9, 9) for _ in range(n)] for _ in range(n)]


def wide_matrix(n, rng):
    # entries up to 2^130: products past 256-bit Kronecker slots
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [[rng.randint(-(2**130), 2**130) for _ in range(n)] for _ in range(n)]


def rect_matrices(alphabet: tuple, rows: int, cols: int) -> list[list]:
    """Every rows x cols matrix over the alphabet."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cells = itertools.product(alphabet, repeat=rows * cols)
    return [[list(c[r * cols : (r + 1) * cols]) for r in range(rows)] for c in cells]


def random_rect_grid(rng):
    """A non-empty rows x cols grid of ints, bools and a few floats."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    rows, cols = rng.randint(1, 5), rng.randint(1, 5)
    values = (-9, -2, -1, 0, 1, 2, 9, True, 0.5, -1.5)
    return [[rng.choice(values) for _ in range(cols)] for _ in range(rows)]


def sorted_lists(alphabet: tuple, lo: int, hi: int) -> list[list]:
    """Every non-decreasing list over a sorted alphabet, lengths lo..hi."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        list(t)
        for n in range(lo, hi + 1)
        for t in itertools.combinations_with_replacement(alphabet, n)
    ]


def edit_inputs(rng: random.Random) -> list[tuple]:
    """Edit-distance inputs beyond bytes: strings, negative and large ints, NaN
    (never equal, even to itself) and unhashable items (not dict keys)."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    words = ["".join(rng.choice("abc") for _ in range(rng.randint(0, 8))) for _ in range(60)]
    big = [[rng.choice((-1, 0, 300)) for _ in range(rng.randint(0, 6))] for _ in range(60)]
    nan = [([NAN], [NAN]), ([1, NAN], [2, NAN])]
    unhashable = [([[1]], [[2]]), ([[1], 2], [[1], 3])]
    return (
        list(zip(words[::2], words[1::2], strict=True))
        + list(zip(big[::2], big[1::2], strict=True))
        + nan
        + unhashable
    )


def signed_perms(lo: int, hi: int) -> list[list]:
    """Every signed permutation of 1..n, n = lo..hi."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        [x * sign for x, sign in zip(p, signs, strict=True)]
        for n in range(lo, hi + 1)
        for p in itertools.permutations(range(1, n + 1))
        for signs in itertools.product((1, -1), repeat=n)
    ]


def parent_arrays(lo: int, hi: int) -> list[list]:
    """Every rooted tree on n = lo..hi nodes as parents[i] < i, root parents[0] = -1."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        [-1, *t][:n]
        for n in range(lo, hi + 1)
        for t in itertools.product(*(range(i) for i in range(1, max(n, 1))))
    ]


def gadget_tree(rng: random.Random) -> tuple[list, list]:
    """Root over a few depth-2 gadgets, preorder-numbered, labels 0/1: the same
    children in mirrored order recur (ordered vs unordered shapes)."""
    parents, labels, todo = [], [], [(-1, 0)]
    while todo:
        parent, depth = todo.pop()
        parents.append(parent)
        labels.append(rng.randint(0, 1))
        fanout = rng.randint(1, 4) if depth == 0 else rng.randint(0, 2) * (depth < 3)
        todo.extend([(len(parents) - 1, depth + 1)] * fanout)
    return parents, labels


def tree_shapes(n: int, rng: random.Random) -> list[list]:
    """Path, star, binary heap, broom and random trees on n nodes."""
    return [
        [i - 1 for i in range(n)],
        [-1] + [0] * (n - 1),
        [(i - 1) // 2 for i in range(n)],
        [i - 1 if i <= n // 2 else n // 2 for i in range(n)],
        [-1] + [rng.randrange(i) for i in range(1, n)],
    ]


def oracle_max_subarray_ninf(a):
    # largest sum of a non-empty contiguous run, folded left to right; -inf for []
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (
            functools.reduce(operator.add, a[i:j], 0)
            for i in range(len(a))
            for j in range(i + 1, len(a) + 1)
        ),
        default=-math.inf,
    )


def oracle_max_product(a):
    # largest product of a non-empty contiguous run, folded left to right; -inf for []
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (
            functools.reduce(operator.mul, a[i:j], 1)
            for i in range(len(a))
            for j in range(i + 1, len(a) + 1)
        ),
        default=-math.inf,
    )


def oracle_closest_pair(a):
    # smallest |a[i] - a[j]| over i < j; inf without a pair
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return min(
        (abs(a[i] - a[j]) for i in range(len(a)) for j in range(i + 1, len(a))),
        default=math.inf,
    )


def oracle_palindrome_str(s):
    # the longest substring equal to its reverse, the leftmost one on a tie; "" for ""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = ""
    for i in range(len(s)):
        for j in range(i + 1, len(s) + 1):
            if s[i:j] == s[i:j][::-1] and j - i > len(best):
                best = s[i:j]
    return best


def oracle_pascal_table(n):
    # C[i][j] = i choose j for j <= i, 0 above the diagonal: n + 1 rows of n + 1 entries
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [[math.comb(i, j) if j <= i else 0 for j in range(n + 1)] for i in range(n + 1)]


def oracle_coprime_pairs(n):
    # (i, j) with 1 <= i < j <= n sharing no divisor above 1, by i then j
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [
        (i, j)
        for i in range(1, n + 1)
        for j in range(i + 1, n + 1)
        if all(i % d or j % d for d in range(2, i + 1))
    ]


def oracle_congruent_pairs(a, modulus):
    # (i, j) with i < j and modulus dividing a[i] - a[j], by i then j
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [
        (i, j) for i in range(len(a)) for j in range(i + 1, len(a)) if (a[i] - a[j]) % modulus == 0
    ]


def oracle_goldbach_pairs(n):
    # (p, q) with p <= q, p + q == n and both prime, by p
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def prime(m):
        return m > 1 and all(m % d for d in range(2, m))

    return [(p, n - p) for p in range(2, n // 2 + 1) if prime(p) and prime(n - p)]


def oracle_convex_hull(points):
    # vertices counter-clockwise from the least point, points in general position:
    # an edge p -> q has every other point strictly on its left
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    pts = sorted(set(points))
    if len(pts) <= 1:
        return pts

    def left(p, q, r):
        return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]) > 0

    nxt = {
        p: q
        for p in pts
        for q in pts
        if p != q and all(left(p, q, r) for r in pts if r != p and r != q)
    }
    hull, p = [pts[0]], nxt[pts[0]]
    while p != pts[0]:
        hull.append(p)
        p = nxt[p]
    return hull


def oracle_distance_matrix(points):
    # squared Euclidean distance between every two points
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [[(p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for q in points] for p in points]


def oracle_knapsack(weights, values, capacity):
    # best total value of a subset of items whose weights sum to at most capacity
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(weights)
    return max(
        sum(values[i] for i in range(n) if mask >> i & 1)
        for mask in range(1 << n)
        if sum(weights[i] for i in range(n) if mask >> i & 1) <= capacity
    )


def oracle_min_coins(coins, amount):
    # fewest coins (unlimited supply) summing to amount; -1 if impossible.
    # A non-positive denomination can never be in a minimum: [2, 0] for 4 is 2.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    usable = sorted({c for c in coins if c >= 1})
    if amount == 0:
        return 0
    for k in range(1, amount + 1):
        for combo in itertools.combinations_with_replacement(usable, k):
            if sum(combo) == amount:
                return k
    return -1


def oracle_activity_selection(activities):
    # largest subset of pairwise non-overlapping activities; touching is allowed:
    # [0, 10], [1, 2], [3, 4] gives 2 (the two short ones)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for mask in range(1 << len(activities)):
        chosen = [activities[i] for i in range(len(activities)) if mask >> i & 1]
        if all(
            not (s1 < f2 and s2 < f1)
            for i, (s1, f1) in enumerate(chosen)
            for s2, f2 in chosen[i + 1 :]
        ):
            best = max(best, len(chosen))
    return best


def oracle_min_rotation(s):
    # index of the lexicographically smallest rotation, the smallest index on a tie
    # (a rotation repeats when s is periodic): "ba" -> 1, "aa" -> 0, "" -> 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return min(range(len(s)), key=lambda i: s[i:] + s[:i], default=0)


def oracle_weighted_interval_scheduling(jobs):
    # largest total profit of pairwise non-overlapping jobs [start, finish, profit);
    # touching is allowed: [0, 1, 1], [0, 2, 5] gives 5, [0, 1, 1], [1, 2, 1] gives 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for mask in range(1 << len(jobs)):
        chosen = [jobs[i] for i in range(len(jobs)) if mask >> i & 1]
        if all(
            not (s1 < f2 and s2 < f1)
            for i, (s1, f1, _p1) in enumerate(chosen)
            for s2, f2, _p2 in chosen[i + 1 :]
        ):
            best = max(best, sum(p for _s, _f, p in chosen))
    return best


def oracle_missing_number(a):
    # the one value of 0..len(a) absent from a: [0, 2] gives 1
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    present = set(a)
    return next(x for x in range(len(a) + 1) if x not in present)


def oracle_binary_search(a, t):
    # first index of t in the sorted list a, or -1 if absent: [1, 1], 1 gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for i, v in enumerate(a):
        if v == t:
            return i
    return -1


def oracle_first_true(lo, hi, predicate):
    # smallest x in lo..hi with predicate(x) true, or None; predicate is assumed
    # monotone (false up to some point, true after): the bisection of a root
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for x in range(lo, hi + 1):
        if predicate(x):
            return x
    return None


def oracle_max_non_adjacent_sum(a):
    # best sum over subsets with no two adjacent (empty subset allowed):
    # [2, 7, 9, 3, 1] gives 12, all-negative gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for mask in range(1 << len(a)):
        if any(mask >> i & 1 and mask >> (i + 1) & 1 for i in range(len(a) - 1)):
            continue
        total = sum(a[i] for i in range(len(a)) if mask >> i & 1)
        if total > best:
            best = total
    return best


def oracle_word_break(s, words):
    # s segments into one or more dictionary words (reuse allowed):
    # "aaaa" with ["aaa", "aa"] is True (aa + aa), "" is False
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    wordset = set(words)
    n = len(s)

    def can(i):
        # quadfix false positive: part of the oracle above: the brute-force
        # reference definition by design.
        if i == n:
            return True
        return any(s[i:j] in wordset and can(j) for j in range(i + 1, n + 1))

    return n > 0 and can(0)


def oracle_is_sum_subset(arr, required_sum):
    # whether some subset of arr sums to required_sum (the empty subset sums to 0):
    # [2, 4, 6, 8], 14 is True (6 + 8), [6, 5, 5], 10 is True (5 + 5)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return any(
        sum(arr[i] for i in range(len(arr)) if mask >> i & 1) == required_sum
        for mask in range(1 << len(arr))
    )


def oracle_is_isomorphic(s, t):
    # s and t have the same equality pattern: "egg"/"add" is True, "ab"/"aa" False
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if len(s) != len(t):
        return False
    return all((s[i] == s[j]) == (t[i] == t[j]) for i in range(len(s)) for j in range(len(s)))


def oracle_h_index(a):
    # largest h with at least h papers at >= h citations: [3, 0, 6, 1, 5] gives 3,
    # [1, 1] gives 1 (domain: citations >= 0)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(h for h in range(len(a) + 1) if sum(1 for c in a if c >= h) >= h)


def oracle_mode(a):
    # distinct values with maximal frequency, sorted: [2, 3, 4, 2, 2] gives [2];
    # empty gives [] (domain: orderable, hashable values)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if not a:
        return []
    top = max(a.count(x) for x in a)
    return sorted({x for x in a if a.count(x) == top})


def oracle_search_sorted_matrix(mat, t):
    # (row, col) of t, 0-based, or (-1, -1) if absent; rows and columns are
    # non-decreasing with distinct entries: [[1, 3], [2, 4]] gives (1, 0) for 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for r in range(len(mat)):
        for c in range(len(mat[r])):
            if mat[r][c] == t:
                return (r, c)
    return (-1, -1)


def _sudoku_solution(b: int) -> list[list[int]]:
    # canonical completed grid for box size b (side b*b):
    # value = (b * (r % b) + r // b + c) % (b*b) + 1
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    s = b * b
    return [[(b * (r % b) + r // b + c) % s + 1 for c in range(s)] for r in range(s)]


def _sudoku_count(grid, cap: int = 2) -> int:
    # number of completions (capped), by MRV search over bitmasks; 0 if the
    # givens conflict. Used only to filter generated cases to unique puzzles.
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    s = len(grid)
    b = int(s**0.5)
    g = [row[:] for row in grid]
    rows = [0] * s
    cols = [0] * s
    boxes = [0] * s
    for r in range(s):
        for c in range(s):
            v = g[r][c]
            if v:
                if not 1 <= v <= s:
                    return 0
                bit = 1 << (v - 1)
                bi = (r // b) * b + c // b
                if rows[r] & bit or cols[c] & bit or boxes[bi] & bit:
                    return 0
                rows[r] |= bit
                cols[c] |= bit
                boxes[bi] |= bit
    full = (1 << s) - 1
    count = 0

    def dfs() -> None:
        # quadfix false positive: a spec input generator or oracle helper: it builds the
        # fixed, small test cases the oracles check, never runs on the analysed program.
        nonlocal count
        if count >= cap:
            return
        best = None
        bestm = 0
        bestn = s + 1
        for r in range(s):
            for c in range(s):
                if g[r][c] == 0:
                    m = full & ~(rows[r] | cols[c] | boxes[(r // b) * b + c // b])
                    if m.bit_count() < bestn:
                        bestn = m.bit_count()
                        best = (r, c)
                        bestm = m
        if best is None:
            count += 1
            return
        r, c = best
        bi = (r // b) * b + c // b
        m = bestm
        while m:
            bit = m & -m
            m ^= bit
            g[r][c] = bit.bit_length()
            rows[r] |= bit
            cols[c] |= bit
            boxes[bi] |= bit
            dfs()
            g[r][c] = 0
            rows[r] ^= bit
            cols[c] ^= bit
            boxes[bi] ^= bit

    dfs()
    return count


def oracle_sudoku(grid):
    # the completion of the puzzle (0 = empty), or None if the givens
    # conflict or no completion exists; search is row-major, digits ascending,
    # so the result is the lexicographically first completion
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    g = [row[:] for row in grid]
    s = len(g)
    b = int(s**0.5)

    def ok(r, c, v):
        # quadfix false positive: part of the oracle above: the brute-force
        # reference definition by design.
        for i in range(s):
            if g[r][i] == v or g[i][c] == v:
                return False
        for i in range(r // b * b, r // b * b + b):
            for j in range(c // b * b, c // b * b + b):
                if g[i][j] == v:
                    return False
        return True

    for r in range(s):
        for c in range(s):
            if g[r][c]:
                v = g[r][c]
                g[r][c] = 0
                good = 1 <= v <= s and ok(r, c, v)
                g[r][c] = v
                if not good:
                    return None

    def dfs():
        # quadfix false positive: part of the oracle above: the brute-force
        # reference definition by design.
        for r in range(s):
            for c in range(s):
                if g[r][c] == 0:
                    for v in range(1, s + 1):
                        if ok(r, c, v):
                            g[r][c] = v
                            if dfs():
                                return True
                            g[r][c] = 0
                    return False
        return True

    return g if dfs() else None


def oracle_remove_digit(n):
    # largest value after deleting one digit of |n| (domain: |n| >= 10)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    s = str(abs(n))
    return max(int(s[:i] + s[i + 1 :]) for i in range(len(s)))


def oracle_largest_divisible_chain_length(a):
    # length of the longest subset in which every two elements divide or are
    # divided by each other (domain: positive ints)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for r in range(len(a) + 1):
        for sub in itertools.combinations(a, r):
            s = sorted(sub)
            if all(s[i + 1] % s[i] == 0 for i in range(len(s) - 1)):
                best = max(best, r)
    return best


def oracle_minimum_cost_path(m):
    # cheapest right/down path sum from the top-left to the bottom-right cell
    # (both endpoints counted); domain: a non-empty matrix of ints
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    rows, cols = len(m), len(m[0])

    def rec(i, j):
        # quadfix false positive: an oracle is the brute-force reference definition
        # by design: it is the slow side everything else is checked against.
        if i == 0 and j == 0:
            return m[0][0]
        if i == 0:
            return rec(i, j - 1) + m[i][j]
        if j == 0:
            return rec(i - 1, j) + m[i][j]
        return m[i][j] + min(rec(i - 1, j), rec(i, j - 1))

    return rec(rows - 1, cols - 1)


def oracle_osa_distance(a, b):
    # optimal string alignment distance: Levenshtein distance plus an
    # adjacent transposition at cost 1, each substring edited at most once
    # (not true Damerau-Levenshtein: "CA" -> "ABC" is 3 here, 2 there)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    memo: dict[tuple[int, int], int] = {}

    def rec(i, j):
        if (i, j) in memo:
            return memo[(i, j)]
        if i == len(a):
            result = len(b) - j
        elif j == len(b):
            result = len(a) - i
        else:
            cost = 0 if a[i] == b[j] else 1
            result = min(
                rec(i + 1, j) + 1,
                rec(i, j + 1) + 1,
                rec(i + 1, j + 1) + cost,
            )
            if i + 1 < len(a) and j + 1 < len(b) and a[i] == b[j + 1] and a[i + 1] == b[j]:
                result = min(result, rec(i + 2, j + 2) + 1)
        memo[(i, j)] = result
        return result

    return rec(0, 0)


def oracle_min_palindrome_cuts(s):
    # minimum cuts partitioning s into palindromes (pieces - 1); "" needs none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    memo: dict[tuple[int, int], int] = {}

    def rec(i, j):
        # cuts for substring s[i:j+1]
        if (i, j) not in memo:
            if i >= j or s[i : j + 1] == s[i : j + 1][::-1]:
                memo[(i, j)] = 0
            else:
                memo[(i, j)] = 1 + min(rec(i, k) + rec(k + 1, j) for k in range(i, j))
        return memo[(i, j)]

    return rec(0, len(s) - 1) if s else 0


def oracle_partition_count(n):
    # number of partitions of n into positive parts, order irrelevant
    # (n >= 0; the empty partition counts once, so p(0) = 1)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    count = 0

    def rec(remaining, largest):
        # quadfix false positive: an oracle is the brute-force reference definition
        # by design: it is the slow side everything else is checked against.
        nonlocal count
        if remaining == 0:
            count += 1
            return
        for part in range(1, min(largest, remaining) + 1):
            rec(remaining - part, part)

    rec(n, n)
    return count


def oracle_longest_palindromic_subsequence_length(s):
    # length of the longest palindromic subsequence ("" -> 0): enumerate
    # every subsequence by mask and keep the longest palindrome
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for mask in range(1 << len(s)):
        sub = "".join(s[i] for i in range(len(s)) if mask & (1 << i))
        if len(sub) > best and sub == sub[::-1]:
            best = len(sub)
    return best


def oracle_josephus(n, k):
    # last person standing when, counting from person 1, every k-th person is
    # eliminated (n >= 1, k >= 1): (7, 3) gives 4, (2, 1) gives 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    circle = list(range(1, n + 1))
    i = 0
    while len(circle) > 1:
        i = (i + k - 1) % len(circle)
        circle.pop(i)
    return circle[0]


def oracle_optimal_merge_cost(files):
    # least total cost of merging all files pairwise (a merge costs the sum
    # of the two sizes), by trying every first merge: [1, 2, 3, 4] costs 19
    # (1+2=3, 3+3=6, 6+4=10); sizes >= 0
    @functools.cache
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def best(state):
        # quadfix false positive: part of the oracle above: the brute-force
        # reference definition by design.
        n = len(state)
        if n <= 1:
            return 0

        # equal sizes give the same first merge: [3, 3, 7] tries (3, 3) and (3, 7) once each
        ans = None
        for i in range(n):
            if i and state[i] == state[i - 1]:
                continue
            for j in range(i + 1, n):
                if j > i + 1 and state[j] == state[j - 1]:
                    continue
                merged = state[i] + state[j]
                rest = list(state[:i] + state[i + 1 : j] + state[j + 1 :])
                bisect.insort(rest, merged)
                c = merged + best(tuple(rest))
                if ans is None or c < ans:
                    ans = c
        return ans

    return best(tuple(sorted(files)))


def oracle_is_prime(n):
    # exactly two divisors (1 and itself): 49 has divisors 1, 7, 49; n < 2 has fewer
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for d in range(1, n + 1) if n % d == 0) == 2


def oracle_discrete_log(g, h, p):
    # smallest x in [0, p) with g^x mod p == h, None if none (p >= 2): 3^4 = 81 = 4 * 17 + 13,
    # so (3, 13, 17) gives 4; an unreduced h (h >= p or h < 0) never matches
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return next((x for x in range(p) if pow(g, x, p) == h), None)


def _same(x, y):
    # list equality as `in`, `count` and `remove` use it: identity first, then ==
    return x is y or x == y


def oracle_remove_all(a, x):
    # the items of a that are not x (list equality), in order: ([1, 2, 1], 1) gives [2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [y for y in a if not _same(y, x)]


def oracle_first_positions(a, queries):
    # for each query, the index of its first occurrence in a (list equality); -1 if absent:
    # ([5, 6, 5], [5, 7]) gives [0, -1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [next((i for i, y in enumerate(a) if _same(y, q)), -1) for q in queries]


def oracle_partition_labels(s):
    # sizes of the most pieces s splits into with no character in two pieces: a cut after i is
    # allowed iff i lies inside no character's span [first, last), counted with a difference
    # array; "abac" gives [3, 1] (the span of "a" is [0, 2))
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    inside = [0] * (len(s) + 1)
    for c in set(s):
        inside[s.find(c)] += 1
        inside[s.rfind(c)] -= 1
    cuts = []
    depth = 0
    for i in range(len(s)):
        depth += inside[i]
        if depth == 0:
            cuts.append(i + 1)
    return [end - start for start, end in zip([0] + cuts, cuts, strict=False)]


def oracle_pivot_index(a):
    # smallest i with the items left of i summing to the items right of i; -1 if none:
    # [1, 7, 3, 6, 5, 6] gives 3 (1 + 7 + 3 = 5 + 6)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    for i in range(n):
        if sum(a[j] for j in range(i)) == sum(a[j] for j in range(i + 1, n)):
            return i
    return -1


def oracle_subarray_min_sum(a):
    # sum of min(a[i:j]) over every non-empty contiguous run: [3, 1, 2] gives 3+1+2+1+1+1 = 9
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return sum(min(a[i:j]) for i in range(n) for j in range(i + 1, n + 1))


def oracle_max_width_ramp(a):
    # largest j - i with i <= j and a[i] <= a[j]; 0 for the empty list: [6, 0, 8, 2, 1, 5] gives 4
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return max((j - i for i in range(n) for j in range(i, n) if a[i] <= a[j]), default=0)


def oracle_distinct_in_windows(a, k):
    # number of distinct items (list equality) in each length-k window, k >= 1:
    # ([1, 2, 1, 3], 2) gives [2, 2, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for i in range(len(a) - k + 1):
        w = a[i : i + k]
        out.append(sum(1 for j in range(k) if not any(_same(w[j], w[m]) for m in range(j))))
    return out


def oracle_anagram_starts(s, p):
    # every i where s[i : i + len(p)] holds each character as often as p does:
    # ("cbaebabacd", "abc") gives [0, 6]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    m = len(p)
    return [
        i
        for i in range(len(s) - m + 1)
        if all(s[i : i + m].count(c) == p.count(c) for c in set(s[i : i + m] + p))
    ]


def oracle_group_anagrams(words):
    # words with the same letter counts in one group; groups by first appearance, words in order:
    # ["eat", "tea", "tan"] gives [["eat", "tea"], ["tan"]]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    groups = []
    for w in words:
        same = [g for g in groups if all(g[0].count(c) == w.count(c) for c in set(g[0] + w))]
        if same:
            same[0].append(w)
            continue
        groups.append([w])
    return groups


def oracle_kth_largest(a, k):
    # the item v with fewer than k items above it and at least k at or above it (1 <= k <= len(a)):
    # ([3, 2, 3, 1], 2) gives 3
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return next(v for v in a if sum(x > v for x in a) < k <= sum(x >= v for x in a))


def oracle_subarray_sums_total(a):
    # sum of sum(a[i:j]) over every non-empty contiguous run: [1, 2] gives 1 + 2 + 3 = 6
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return sum(sum(a[i:j]) for i in range(n) for j in range(i + 1, n + 1))


def oracle_odd_sum_subarrays(a):
    # number of non-empty contiguous runs with an odd sum: [1, 2] gives 2 ([1] and [1, 2])
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return sum(1 for i in range(n) for j in range(i + 1, n + 1) if sum(a[i:j]) % 2 == 1)


def oracle_multiples_sum(n):
    # sum of the k in [0, n) divisible by 3 or 5: 10 gives 3 + 5 + 6 + 9 = 23; n <= 0 gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(k for k in range(n) if k % 3 == 0 or k % 5 == 0)


def oracle_figurate_intersection(n):
    # x <= n with x = T(i) = P(j) = H(k) for some i, j, k >= 1, ascending: 40755 gives [1, 40755]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def upto(f):
        k, out = 1, set()
        while f(k) <= n:
            out.add(f(k))
            k += 1
        return out

    tri = upto(lambda k: k * (k + 1) // 2)
    pent = upto(lambda k: k * (3 * k - 1) // 2)
    hexa = upto(lambda k: k * (2 * k - 1))
    return sorted(tri & pent & hexa)


def streak(n):
    # largest k with i + 1 dividing n + i for every i < k: 13 gives 4 (13, 14, 15, 16 by 1..4)
    k = 1
    while (n + k) % (k + 1) == 0:
        k += 1
    return k


def oracle_streak_count(s, n_max):
    # how many n with 1 < n < n_max have streak(n) == s (Euler 601): (3, 14) gives 1 (n = 7)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for n in range(2, n_max) if streak(n) == s)


def oracle_eulercoin_sum(inc, mod):
    # sum of the terms k * inc mod m (k = 1..m-1) smaller than every earlier term (Euler 700):
    # (2, 5) walks 2, 4, 1, 3 and gives 2 + 1 = 3
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best, total = mod, 0
    for k in range(1, mod):
        v = k * inc % mod
        if v < best:
            best, total = v, total + v
    return total


def eulercoin_cases(rng):
    # moduli up to 3000 with a coprime increment (the non-coprime draws are dropped)
    draws = [(rng.randint(-50, 6000), rng.randint(2, 3000)) for _ in range(160)]
    return [(inc, mod) for inc, mod in draws if math.gcd(inc, mod) == 1]


def oracle_prime_pair_connection(p1, p2):
    # smallest x * 10^d + p1 (x >= 0, d the digit count of p1) divisible by p2 (Euler 134):
    # (19, 23) gives 1219 = 23 * 53. x runs through every residue below p2, so None past it
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    step = 10 ** len(str(p1))
    return next((x * step + p1 for x in range(p2) if (x * step + p1) % p2 == 0), None)


def coprime_to_ten(limit):
    # the moduli 1..limit sharing no factor with 10: x * 10^d + p1 then always reaches 0 mod them
    return [m for m in range(1, limit + 1) if m % 2 and m % 5]


def oracle_totient(n):
    # Euler's phi: the k in 1..n with gcd(k, n) == 1; 12 gives 4 (1, 5, 7, 11), n <= 0 gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def oracle_binom_prime_factor_sum(n, r):
    # sum of the prime factors of C(n, r) with multiplicity (Euler 231), 0 <= r <= n:
    # C(10, 3) = 120 = 2^3 * 3 * 5 gives 14
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    c, total, d = math.comb(n, r), 0, 2
    while c > 1:
        while c % d == 0:
            c, total = c // d, total + d
        d += 1
    return total


def oracle_totient_chain_lengths(limit):
    # for n = 0..L the number of terms in n, phi(n), phi(phi(n)), ..., 1 (0 for n = 0)
    # (Euler 214): 5, 4, 2, 1 makes [0, 1, 2, 3, 3, 4] for L = 5
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = [0]
    for n in range(1, limit + 1):
        length, m = 1, n
        while m > 1:
            m, length = oracle_totient(m), length + 1
        out.append(length)
    return out


def oracle_reciprocal_pair_count(n):
    # pairs 1 <= x <= y with 1/x + 1/y = 1/n (Euler 108): x runs over n+1..2n and
    # y = n x / (x - n) must be whole; 4 gives 3 (5 + 20, 6 + 12, 8 + 8), n <= 0 gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for x in range(n + 1, 2 * n + 1) if n * x % (x - n) == 0)


def oracle_divisor_power_summatory(n, k, m):
    # sum over i = 1..n of sigma_k(i) = sum of d^k over the divisors d of i, mod M (Euler 401),
    # walked as every pair (d, i = d * q <= n): (6, 2, 10^9) gives 1 + 5 + 10 + 21 + 26 + 50 = 113
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(pow(d, k, m) for d in range(1, n + 1) for _i in range(d, n + 1, d)) % m


def oracle_floor_div_sum(n):
    # D(n): the divisor counts of 1..n summed (OEIS A006218): tau(1..4) = 1, 2, 2, 3 gives 8
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(sum(1 for d in range(1, k + 1) if k % d == 0) for k in range(1, n + 1))


BLOCK_MIN = 3  # shortest block of block_fill_count (Euler 114)


def oracle_block_fill_count(n):
    # rows of n cells, each filled or empty, every maximal filled run at least 3 long (Euler 114):
    # 0/1 rows read by an automaton on the open run length (capped at 3); 7 gives 17
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    open_runs = [1] + [0] * BLOCK_MIN  # rows so far ending in a run of length 0, 1, 2, >= 3
    for _ in range(n):
        closed = open_runs[0] + open_runs[BLOCK_MIN]
        open_runs = [closed, open_runs[0], open_runs[1], open_runs[2] + open_runs[3]]
    return open_runs[0] + open_runs[BLOCK_MIN]


def oracle_aliquot_sums_upto(n):
    # for k = 0..n the sum of the divisors of k below k (s(0) = 0; Euler 21/23/95):
    # 6 gives [0, 0, 1, 1, 3, 1, 6] (6 = 1 + 2 + 3 is perfect)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(d for d in range(1, k) if k % d == 0) for k in range(n + 1)]


def oracle_divisor_counts_upto(n):
    # for k = 0..n the number of divisors of k (tau(0) = 0; Euler 12/179, OEIS A000005):
    # 6 gives [0, 1, 2, 2, 3, 2, 4]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(1 for d in range(1, k + 1) if k % d == 0) for k in range(n + 1)]


def oracle_divisor_square_sums_upto(n):
    # for k = 0..n the squares of the divisors of k summed (sigma_2(0) = 0; Euler 211,
    # OEIS A001157): 4 gives [0, 1, 5, 10, 21]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(d * d for d in range(1, k + 1) if k % d == 0) for k in range(n + 1)]


def oracle_totients_upto(n):
    # for k = 0..n Euler's phi(k) (phi(0) = 0; Euler 69/70/72, OEIS A000010):
    # 6 gives [0, 1, 1, 2, 2, 4, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [oracle_totient(k) for k in range(n + 1)]


def oracle_mobius_upto(n):
    # for k = 0..n the Moebius function from its defining sum: mu(1) = 1 and the mu(d) over
    # the divisors d of k > 1 sum to 0 (mu(0) = 0; Euler 193/464, OEIS A008683):
    # 6 gives [0, 1, -1, -1, 0, -1, 1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    mu = [0] * (n + 1)
    for k in range(1, n + 1):
        mu[k] = 1 if k == 1 else -sum(mu[d] for d in range(1, k) if k % d == 0)
    return mu


def oracle_smallest_factor_upto(n):
    # for k = 0..n the smallest prime factor of k, k itself for k < 2 (OEIS A020639):
    # the smallest divisor above 1 is prime; 6 gives [0, 1, 2, 3, 2, 5, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [k if k < 2 else next(d for d in range(2, k + 1) if k % d == 0) for k in range(n + 1)]


def oracle_radicals_upto(n):
    # for k = 0..n the product of the distinct primes dividing k (rad(0) = 0, rad(1) = 1;
    # Euler 124, OEIS A007947): a prime has exactly two divisors; 6 gives [0, 1, 2, 3, 2, 5, 6]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def two_divisors(p):
        return sum(1 for d in range(1, p + 1) if p % d == 0) == 2

    return [
        math.prod(p for p in range(2, k + 1) if k % p == 0 and two_divisors(p)) if k else 0
        for k in range(n + 1)
    ]


def oracle_first_n_primes(n):
    # the first n primes in order, k prime iff no d in 2..isqrt(k) divides it (Euler 7,
    # OEIS A000040): 5 gives [2, 3, 5, 7, 11], n <= 0 gives []
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out, k = [], 2
    while len(out) < n:
        if all(k % d for d in range(2, math.isqrt(k) + 1)):
            out.append(k)
        k += 1
    return out


def oracle_smallest_prime_factor_sum(n):
    # the smallest prime factors of 2..n summed (Euler 521): 2 + 3 + 2 + 5 + 2 gives 14 for 6
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(oracle_smallest_factor_upto(n)[2:])


def oracle_squarefree_count(n):
    # how many k in 1..n no square d^2 > 1 divides (Euler 193, OEIS A013928 shifted):
    # 10 gives 7 (4, 8 and 9 are not squarefree)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for k in range(1, n + 1) if all(k % (d * d) for d in range(2, math.isqrt(k) + 1)))


def oracle_semiprime_count(n):
    # how many k <= n are p * q for primes p <= q (Euler 187, OEIS A072000): factorisation is
    # unique, so count the prime pairs; 10 gives 4 (4, 6, 9, 10)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    primes = [p for p in range(2, n // 2 + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]
    return sum(1 for i, p in enumerate(primes) for q in primes[i:] if p * q <= n)


def oracle_smooth_count(limit, bound):
    # how many k in 1..L have every prime factor <= B (1 included; Euler 204): k is B-smooth
    # when dividing out every d in 2..B leaves 1; (15, 3) gives 1, 2, 3, 4, 6, 8, 9, 12 = 8
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    count = 0
    for k in range(1, limit + 1):
        m = k
        for d in range(2, bound + 1):
            while m % d == 0:
                m //= d
        count += m == 1
    return count


def oracle_cube_full_divisor_count(n):
    # S(N): for every k in 1..N its cube-full divisors counted, d cube-full when every prime
    # in d appears at least cubed (1 included; Euler 694): 16 gives 16 + 2 + 1 = 19 (1, 8, 16)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def cube_full(d):
        # quadfix false positive: part of the oracle above: the brute-force
        # reference definition by design.
        p = 2
        while d > 1:
            e = 0
            while d % p == 0:
                d, e = d // p, e + 1
            if 0 < e < 3:
                return False
            p += 1
        return True

    full = [False] + [cube_full(d) for d in range(1, n + 1)]
    return sum(1 for k in range(1, n + 1) for d in range(1, k + 1) if k % d == 0 and full[d])


def oracle_eight_divisor_count(n):
    # how many k in 1..N have exactly eight divisors, divisors counted in pairs (d, k // d) for
    # d <= isqrt(k) (Euler 501): 100 gives 10 (24, 30, 40, 42, 54, 56, 66, 70, 78, 88)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def divisors(k):
        r = math.isqrt(k)
        return 2 * sum(1 for d in range(1, r + 1) if k % d == 0) - (r * r == k)

    return sum(1 for k in range(1, n + 1) if divisors(k) == 8)


def oracle_gcd_pair_sum(n):
    # gcd(i, j) summed over 1 <= i <= j <= N, every pair (Euler 625): 2 gives
    # gcd(1, 1) + gcd(1, 2) + gcd(2, 2) = 4, 10 gives 122
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(math.gcd(i, j) for j in range(1, n + 1) for i in range(1, j + 1))


def oracle_coprime_pair_count(n):
    # pairs 1 <= i < j <= n with gcd(i, j) = 1 (Euler 355's Co): 4 gives
    # (1,2) (1,3) (1,4) (2,3) (3,4) = 5
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for j in range(2, n + 1) for i in range(1, j) if math.gcd(i, j) == 1)


def oracle_range_lcm_sum(n):
    # lcm(s1, s1 + 1, ..., s2) summed over 1 <= s1 <= s2 <= N, each lcm the least common
    # multiple of the run (Euler 858's G): 3 gives 1 + 2 + 3 + 2 + 6 + 6 = 20
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(math.lcm(*range(s1, s2 + 1)) for s1 in range(1, n + 1) for s2 in range(s1, n + 1))


def oracle_sum_two_squares(n):
    # how many pairs 0 <= a <= b have a^2 + b^2 = N, every pair with b^2 <= N tried
    # (Euler 273's F2): 25 gives 0^2 + 5^2 and 3^2 + 4^2 = 2, 0 gives 0^2 + 0^2 = 1
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if n < 0:
        return 0
    return sum(1 for b in range(math.isqrt(n) + 1) for a in range(b + 1) if a * a + b * b == n)


def oracle_right_triangle_count(p):
    # how many right triangles with integer sides a < b < c have perimeter p, every (a, b)
    # with c = p - a - b tried (Euler 39): 12 gives (3, 4, 5), 120 gives three
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(
        1
        for a in range(1, p)
        for b in range(a + 1, p)
        if p - a - b > b and a * a + b * b == (p - a - b) ** 2
    )


def oracle_max_window_product(a, k):
    # the largest product of k consecutive items (items >= 0, k >= 1), 0 when a has no
    # window of k (Euler 8): [3, 0, 2, 5] with k = 2 gives 2 * 5 = 10
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max((math.prod(a[i : i + k]) for i in range(len(a) - k + 1)), default=0)


def oracle_power_of_two_with_prefix(prefix, n, limit):
    # the n-th j in 0..limit - 1 (counted from 1) whose 2^j starts with the decimal digits of
    # prefix, that is 2^j in [prefix * 10^m, (prefix + 1) * 10^m) for some m >= 0, or -1 when
    # there are fewer than n (Euler 686): (12, 1, 100) gives 7 (128), (12, 2, 100) gives 80
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if prefix < 1 or n < 1:
        return -1  # no power of two starts with 0 or a minus sign; no 0-th match
    d = len(str(prefix))
    count = 0
    for j in range(max(limit, 0)):
        p = 1 << j
        # log10(2) > 0.3, so 2^j has more than 3j // 10 digits: start m just below the answer
        m = max(0, 3 * j // 10 - d)
        while (prefix + 1) * 10**m <= p:
            m += 1
        if prefix * 10**m <= p:
            count += 1
            if count == n:
                return j
    return -1


def divisor_power_cases(rng):
    # bounds to 3000, exponents 0..4 (4 has no closed form in the library), fixed and drawn moduli
    return [
        (
            rng.randint(0, 3000),
            rng.randint(0, 4),
            rng.choice((1, 2, 1000, 10**9 + 7, rng.randint(3, 99))),
        )
        for _ in range(120)
    ]


def binom_triangle_sum(first, top):
    # sum of C(i, j) over first <= j <= i < top, from Pascal's rule: first 0, top 3 gives 1 + 2 + 4
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    rows = [[1]]
    for _ in range(top - 1):
        prev = rows[-1]
        rows.append([1, *(prev[j] + prev[j + 1] for j in range(len(prev) - 1)), 1])
    return sum(rows[i][j] for j in range(first, top) for i in range(j, top))


def oracle_binom_sum_incl(n):
    # sum over j = 0..n, i = j..n of C(i, j): n = 2 gives 3 + 3 + 1 = 7
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return binom_triangle_sum(0, n + 1)


def oracle_binom_sum_excl(n):
    # sum over j = 0..n-1, i = j..n-1 of C(i, j): n = 3 gives 3 + 3 + 1 = 7
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return binom_triangle_sum(0, n)


def oracle_binom_sum_pos(n):
    # sum over j = 1..n, i = j..n of C(i, j): n = 3 gives 6 + 4 + 1 = 11
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return binom_triangle_sum(1, n + 1)


def _random_brackets(rng):
    # half balanced (built with a stack), half corrupted: random strings are almost never valid
    pairs = ("()", "[]", "{}")
    out, stack = [], []
    for _ in range(rng.randint(0, 14)):
        if stack and rng.random() < 0.5:
            out.append(stack.pop())
            continue
        pair = rng.choice(pairs)
        out.append(pair[0])
        stack.append(pair[1])
    out.extend(reversed(stack))
    if out and rng.random() < 0.5:
        out[rng.randrange(len(out))] = rng.choice("()[]{}")
    return "".join(out)


def shapes(n: int, rng: random.Random, low: int = 0) -> list[list]:
    """Adversarial shapes: different algorithms hit their worst case on different
    ones, so cost is the maximum over all of them."""
    return [
        list(range(low, low + n)),  # increasing
        list(range(low + n, low, -1)),  # decreasing
        [low + 1] * n,  # constant (ties everywhere)
        [low + (i % 2) for i in range(n)],  # zig-zag
        [rng.randint(low, low + 50) for _ in range(n)],
    ]


def general_position(rng: random.Random, k: int, span: int = 5) -> list[tuple]:
    """k grid points, no three collinear, chosen greedily in a seeded shuffle."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    grid = [(x, y) for x in range(-span, span + 1) for y in range(-span, span + 1)]
    rng.shuffle(grid)
    chosen: list[tuple] = []
    for q in grid:
        if len(chosen) == k:
            break
        if all(
            (b[0] - a[0]) * (q[1] - a[1]) != (b[1] - a[1]) * (q[0] - a[0])
            for a, b in itertools.combinations(chosen, 2)
        ):
            chosen.append(q)
    return chosen


def hull_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        pts = general_position(rng, rng.randint(0, 9))
        cases.append((pts + pts[: rng.randint(0, 2)],))  # a repeated point is one point
    return cases


def hull_exhaustive() -> Iterable[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    grid = [(x, y) for x in range(4) for y in range(4)]
    for k in range(5):
        for pts in itertools.combinations(grid, k):
            collinear = any(
                (b[0] - a[0]) * (c[1] - a[1]) == (b[1] - a[1]) * (c[0] - a[0])
                for a, b, c in itertools.combinations(pts, 3)
            )
            if not collinear:
                yield (list(pts),)


def knapsack_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(200):
        k = rng.randint(0, 8)
        cases.append(
            (
                [rng.randint(0, 10) for _ in range(k)],
                [rng.randint(-3, 20) for _ in range(k)],
                rng.randint(0, 30),
            )
        )
    return cases


def min_coins_cases(rng: random.Random) -> list[tuple]:
    # distinct denominations: duplicate coins make the recursive surface form
    # branch on identical sub-amounts and blow the identification budget
    # (duplicates are covered by the adversarial test instead)
    cases = []
    for _ in range(300):
        cases.append(
            (
                rng.sample(range(1, 8), rng.randint(0, 5)),
                rng.randint(0, 12),
            )
        )
    return cases


def activity_selection_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        acts = []
        for _ in range(rng.randint(0, 7)):
            s = rng.randint(0, 6)
            acts.append([s, s + rng.randint(1, 4)])
        cases.append((acts,))
    return cases


def weighted_interval_scheduling_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        jobs = []
        for _ in range(rng.randint(0, 8)):
            s = rng.randint(0, 6)
            jobs.append([s, s + rng.randint(1, 4), rng.randint(0, 9)])
        cases.append((jobs,))
    return cases


MISSING_NUMBER_MIN = 96  # shortest list the guarded xor fold is worth (Spec.min_len)


def missing_number_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    # short lists, then some long enough to pass the guard's length check
    sizes = [rng.randint(0, 12) for _ in range(300)]
    sizes += [MISSING_NUMBER_MIN + k for k in range(20)]
    for n in sizes:
        missing = rng.randint(0, n)
        a = [x for x in range(n + 1) if x != missing]
        rng.shuffle(a)
        cases.append((a,))
    return cases


def binary_search_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        a = sorted(rng.randint(0, 6) for _ in range(rng.randint(0, 12)))
        cases.append((a, rng.randint(-1, 7)))
    return cases


def first_true_exhaustive() -> Iterable[tuple]:
    # every lo, hi in a small range (hi may be below lo) against threshold and
    # constant monotone predicates
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    predicates = (
        lambda x: x >= -2,
        lambda x: x >= 0,
        lambda x: x >= 2,
        lambda x: x >= 5,
        lambda x: True,
        lambda x: False,
    )
    for lo in range(-2, 5):
        for hi in range(-3, 5):
            for predicate in predicates:
                yield (lo, hi, predicate)


def first_true_cases(rng: random.Random) -> list[tuple]:
    # random ranges and thresholds, including thresholds outside the range
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        lo = rng.randint(-100, 100)
        hi = lo + rng.randint(-5, 100)
        threshold = rng.randint(lo - 10, hi + 10)
        cases.append((lo, hi, lambda x, t=threshold: x >= t))
    return cases


def max_non_adjacent_sum_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        cases.append(([rng.randint(-3, 6) for _ in range(rng.randint(0, 10))],))
    return cases


def word_break_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        s = "".join(rng.choice("abc") for _ in range(rng.randint(0, 10)))
        # plant a few substrings of s so True cases occur, plus noise words
        words = []
        for _ in range(rng.randint(0, 3)):
            if s:
                i = rng.randint(0, len(s) - 1)
                j = rng.randint(i + 1, len(s))
                words.append(s[i:j])
            else:
                words.append(rng.choice("abc"))
        for _ in range(rng.randint(0, 2)):
            words.append("".join(rng.choice("abc") for _ in range(rng.randint(1, 3))))
        cases.append((s, words))
    return cases


def subset_sum_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        arr = [rng.randint(1, 10) for _ in range(rng.randint(0, 12))]
        # 50% plant a target that is a subset sum so True cases occur
        if arr and rng.random() < 0.5:
            mask = rng.getrandbits(len(arr))
            target = sum(arr[i] for i in range(len(arr)) if mask >> i & 1)
        else:
            target = rng.randint(0, 30)
        cases.append((arr, target))
    # an item far above the target: no bit or table row can stand for it
    cases += [([10**20], 1), ([1, 10**20, 2], 3), ([10**20, 2], 3)]
    return cases


def is_isomorphic_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        s = "".join(rng.choice("abc") for _ in range(rng.randint(0, 10)))
        if rng.random() < 0.5:
            # plant an isomorphic t: one fresh image per distinct character
            images = rng.sample("xyzpq", len(set(s)))
            mapping = dict(zip(sorted(set(s)), images, strict=True))
            t = "".join(mapping[c] for c in s)
        else:
            t = "".join(rng.choice("abcxyz") for _ in range(rng.randint(0, 10)))
        cases.append((s, t))
    return cases


def comparison_sort_exhaustive() -> list[tuple]:
    # one item family per list: ints (with 1 == True), int/float, str, tuples
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    families = (
        ((-1, 0, 1), 6),
        ((True, 0, -0.5), 4),
        (("", "a", "b"), 4),
        (((), (0,), (0, 1)), 3),
    )
    return [(a,) for alphabet, hi in families for a in lists(alphabet, 0, hi)]


def comparison_sort_cases(rng: random.Random) -> list[tuple]:
    # wide ints (no counting sort can index them), floats, strings, tuples,
    # (int, str) tuples, frozensets that nest (a chain: `<` is total there),
    # [int, str] lists, mutable sets that nest, bytes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    families = (
        lambda: rng.randint(-SORT_WIDE, SORT_WIDE),
        lambda: rng.uniform(-10, 10),
        lambda: "".join(rng.choice("ab") for _ in range(rng.randint(0, 3))),
        lambda: tuple(rng.randint(0, 2) for _ in range(rng.randint(0, 2))),
        lambda: (rng.randint(0, 2), rng.choice("ab"))[: rng.randint(0, 2)],
        lambda: frozenset(range(rng.randint(0, 4))),
        lambda: [rng.randint(0, 2), rng.choice("ab")][: rng.randint(0, 2)],
        lambda: set(range(rng.randint(0, 4))),
        lambda: bytes(rng.choice(b"ab") for _ in range(rng.randint(0, 3))),
    )
    return [([item() for _ in range(rng.randint(0, 20))],) for item in families for _ in range(75)]


SORT_KEYS = ("a", "b")  # sort_by_key fields; str keys: an int key would be widened


def sort_by_key_exhaustive() -> list[tuple]:
    # field "a" from one value family, "b" a tag in 0..1 that shows tie order;
    # int rows sorted by either field
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    families = (
        ((-1, 0, 1), 3, SORT_KEYS),
        ((True, 0, -0.5), 2, ("a",)),
        (("", "a", "b"), 2, ("a",)),
    )
    cases: list[tuple] = []
    for alphabet, hi, keys in families:
        row_kinds = [(v, t) for v in alphabet for t in (0, 1)]
        for kinds in lists(row_kinds, 0, hi):
            cases.extend(([{"a": v, "b": t} for v, t in kinds], k) for k in keys)
    return cases


def order_rows_exhaustive() -> Iterable[tuple]:
    # rows of length <= 2 with values in {0, 1, None}, ordered by one or two
    # keys over {a, b} in either direction
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    universe = [{"a": a, "b": b} for a in (0, 1, None) for b in (0, 1, None)]
    key_atoms = [(column, descending) for column in ("a", "b") for descending in (False, True)]
    keys = [[atom] for atom in key_atoms] + [
        [first, second] for first in key_atoms for second in key_atoms
    ]
    for rs in lists(universe, 0, 2):
        for key_list in keys:
            yield ([dict(r) for r in rs], [tuple(k) for k in key_list])


def order_rows_cases(rng: random.Random) -> list[tuple]:
    # int, float or str families with None mixed in, 1-2 keys
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        family = rng.choice(("int", "float", "str"))

        def value(family=family):
            if rng.random() < 0.2:
                return None
            if family == "int":
                return rng.randint(-3, 3)
            if family == "float":
                return rng.uniform(-2, 2)
            return rng.choice(("", "a", "b", "aa"))

        rs = [{"a": value(), "b": value()} for _ in range(rng.randint(0, 15))]
        columns = [rng.choice(("a", "b")) for _ in range(rng.randint(1, 2))]
        keys = [(column, rng.random() < 0.5) for column in columns]
        cases.append((rs, keys))
    return cases


def group_rows_exhaustive() -> Iterable[tuple]:
    # rows of length <= 2 over a 3x3 value grid, grouped by a, b, both or nothing
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    universe = [{"a": a, "b": b} for a in (0, 1, None) for b in (0, 1, None)]
    column_sets: list[list[str]] = [["a"], ["b"], ["a", "b"], []]
    for rs in lists(universe, 0, 2):
        for columns in column_sets:
            yield ([dict(r) for r in rs], list(columns))


def group_rows_cases(rng: random.Random) -> list[tuple]:
    # random rows with repeated key combinations and some None values
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        rs = [
            {
                "a": rng.choice((0, 1, 2, None)),
                "b": rng.choice((0, 1, None)),
                "c": rng.randint(0, 2),
            }
            for _ in range(rng.randint(0, 20))
        ]
        columns = rng.sample(["a", "b", "c"], rng.randint(0, 3))
        cases.append((rs, columns))
    return cases


def sort_by_key_cases(rng: random.Random) -> list[tuple]:
    # wide ints, floats, strings; rows sometimes carry a third field
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    families = (
        lambda: rng.randint(-SORT_WIDE, SORT_WIDE),
        lambda: rng.randint(-2, 2),
        lambda: rng.uniform(-10, 10),
        lambda: "".join(rng.choice("ab") for _ in range(rng.randint(0, 3))),
    )

    def row(item):
        r = {"a": item(), "b": item()}
        if rng.random() < 0.5:
            r["c"] = rng.randint(0, 9)
        return r

    return [
        ([row(item) for _ in range(rng.randint(0, 20))], rng.choice(SORT_KEYS))
        for item in families
        for _ in range(75)
    ]


def search_sorted_matrix_exhaustive() -> list[tuple]:
    # two fillings per shape: row-major (flattening sorted) and column-major
    # (rows and columns sorted, flattening not: [[0, 2], [1, 3]])
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [([], 0), ([[]], 0)]
    for total in range(1, 7):
        vals = list(range(total))
        for rows in range(1, total + 1):
            if total % rows:
                continue
            cols = total // rows
            mats = [
                [vals[r * cols : (r + 1) * cols] for r in range(rows)],
                [[vals[c * rows + r] for c in range(cols)] for r in range(rows)],
            ]
            for mat in mats:
                cases.extend((mat, t) for t in range(total + 1))
    return cases


def search_sorted_matrix_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        rows = rng.randint(1, 5)
        cols = rng.randint(1, 5)
        vals = sorted(rng.sample(range(60), rows * cols))
        if rng.random() < 0.5:
            mat = [[vals[c * rows + r] for c in range(cols)] for r in range(rows)]
        else:
            mat = [vals[r * cols : (r + 1) * cols] for r in range(rows)]
        t = rng.choice(vals) if rng.random() < 0.7 else rng.randint(0, 60)
        cases.append((mat, t))
    return cases


def josephus_cases(rng: random.Random) -> list[tuple]:
    return [(rng.randint(1, 60), rng.randint(1, 20)) for _ in range(300)]


def _sudoku_shuffled(rng: random.Random, b: int) -> list[list[int]]:
    # a random completed grid: relabel digits and shuffle bands/rows, then
    # the same for columns (via transpose), applied to the canonical grid
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    s = b * b
    digits = list(range(1, s + 1))
    rng.shuffle(digits)
    g = [[digits[v - 1] for v in row] for row in _sudoku_solution(b)]

    def shuffle_bands(rows):
        # quadfix false positive: a spec input generator or oracle helper: it builds the
        # fixed, small test cases the oracles check, never runs on the analysed program.
        order = []
        band_order = list(range(b))
        rng.shuffle(band_order)
        for band in band_order:
            inner = list(range(b))
            rng.shuffle(inner)
            order.extend(band * b + i for i in inner)
        return [rows[i] for i in order]

    g = shuffle_bands(g)
    g = shuffle_bands([list(col) for col in zip(*g, strict=True)])
    return [list(col) for col in zip(*g, strict=True)]


def _sudoku_random_puzzle(rng: random.Random) -> tuple:
    # a uniquely-solvable puzzle: empty ~40 cells of a completed grid and
    # keep the puzzle only if the completion is unique (else retry, then
    # empty fewer cells)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    b = 3 if rng.random() < 0.8 else 2
    s = b * b
    wanted = 40 if b == 3 else 9
    for attempt in range(12):
        puz = _sudoku_shuffled(rng, b)
        for idx in rng.sample(range(s * s), max(1, wanted - 4 * attempt)):
            puz[idx // s][idx % s] = 0
        if _sudoku_count(puz) == 1:
            return (puz,)
    return (puz,)


def sudoku_exhaustive() -> list[tuple]:
    # 4x4 puzzles with up to 4 cells emptied from the canonical solution,
    # filtered to unique completions, plus one unsolvable and one
    # box-conflicting puzzle (both have no completion)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    sol = _sudoku_solution(2)
    cases = []
    for k in range(5):
        for empty in itertools.combinations(range(16), k):
            puz = [row[:] for row in sol]
            for idx in empty:
                puz[idx // 4][idx % 4] = 0
            if _sudoku_count(puz) == 1:
                cases.append((puz,))
    cases.append(([[0, 0, 3, 4], [0, 2, 0, 0], [1, 0, 0, 0], [2, 0, 0, 0]],))
    cases.append(([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],))
    return cases


def sudoku_cases(rng: random.Random) -> list[tuple]:
    return [_sudoku_random_puzzle(rng) for _ in range(300)]


def sudoku_worst(n: int, rng: random.Random) -> list[tuple]:
    # canonical 9x9 solution with the first 81*n//200 cells emptied
    # row-major (clamped to the board): sizes 50..200 span 20..81 empties,
    # over which the scan solver's tries grow much faster than MRV's scans
    puz = _sudoku_solution(3)
    for idx in range(min(81, n * 81 // 200)):
        puz[idx // 9][idx % 9] = 0
    return [(puz,)]


def remove_digit_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        digits = rng.randint(2, 15)
        s = str(rng.randint(1, 9)) + "".join(str(rng.randint(0, 9)) for _ in range(digits - 1))
        n = int(s)
        cases.append((-n if rng.random() < 0.3 else n,))
    return cases


def remove_digit_worst(n: int, rng: random.Random) -> list[tuple]:
    # the n-digit number of all 9s: trying every deletion builds and parses
    # n candidates of n - 1 digits (quadratic on the clock), while the
    # descent scan walks all n digits before deleting the last
    return [(int("9" * n),)]


def largest_divisible_chain_exhaustive() -> list[tuple]:
    # every subset of 1..6, plus duplicate-heavy lists (equal values divide)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for r in range(7):
        for sub in itertools.combinations(range(1, 7), r):
            cases.append((list(sub),))
    cases.append(([1, 1, 1],))
    cases.append(([2, 2, 4],))
    return cases


def largest_divisible_chain_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [([rng.randint(1, 30) for _ in range(rng.randint(0, 12))],) for _ in range(300)]


def largest_divisible_chain_worst(n: int, rng: random.Random) -> list[tuple]:
    # 1..n: the densest divisibility structure (the most chains to visit)
    return [(list(range(1, n + 1)),)]


def minimum_cost_path_exhaustive() -> list[tuple]:
    # small shapes over small values: <= 2x2 over 1..3, <= 3x3 over 1..2
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for rows, cols, values in (
        (1, 1, (1, 2, 3)),
        (1, 2, (1, 2, 3)),
        (2, 1, (1, 2, 3)),
        (2, 2, (1, 2, 3)),
        (2, 3, (1, 2)),
        (3, 2, (1, 2)),
        (3, 3, (1, 2)),
    ):
        for flat in itertools.product(values, repeat=rows * cols):
            cases.append(([list(flat[r * cols : (r + 1) * cols]) for r in range(rows)],))
    return cases


def minimum_cost_path_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        rows = rng.randint(1, 6)
        cols = rng.randint(1, 6)
        cases.append(([[rng.randint(-9, 20) for _ in range(cols)] for _ in range(rows)],))
    return cases


def minimum_cost_path_worst(n: int, rng: random.Random) -> list[tuple]:
    # an n x 2 matrix of 1s: enumeration visits every prefix of every path
    # (~n^2), the DP touches each cell once (~n); square shapes make the
    # enumeration unmeasurable (binomially many paths)
    return [([[1, 1] for _ in range(n)],)]


def osa_distance_exhaustive() -> list[tuple]:
    # every pair of strings over {a, b} of length <= 4
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    strs = ["".join(p) for length in range(5) for p in itertools.product("ab", repeat=length)]
    return [(a, b) for a in strs for b in strs] + [("CA", "ABC"), ("abc", "acb")]


def osa_distance_cases(rng: random.Random) -> list[tuple]:
    # lengths <= 7: the unmemoized recursion stays inside the identify budget
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    def rand_str() -> str:
        return "".join(rng.choice("abc") for _ in range(rng.randint(0, 7)))

    return [(rand_str(), rand_str()) for _ in range(300)]


def osa_distance_worst(n: int, rng: random.Random) -> list[tuple]:
    # ("a" * n, "ab"): the unmemoized recursion explores every lattice path
    # (~n^2 calls with a 2-char target), the DP fills n x 2 cells (linear)
    return [("a" * n, "ab")]


def min_palindrome_cuts_exhaustive() -> list[tuple]:
    # every string over {a, b} of length <= 7, plus a few 3-letter shapes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [("".join(p),) for length in range(8) for p in itertools.product("ab", repeat=length)]
    cases += [("abc",), ("abcba",), ("abca",), ("racecar",)]
    return cases


def min_palindrome_cuts_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [("".join(rng.choice("abc") for _ in range(rng.randint(0, 10))),) for _ in range(300)]


def min_palindrome_cuts_worst(n: int, rng: random.Random) -> list[tuple]:
    # "a" * n: every candidate piece is a palindrome, so the slow form's
    # end-to-end rescans never stop early (~n^3), the DP table is O(1) per pair
    return [("a" * n,)]


def partition_count_exhaustive() -> list[tuple]:
    return [(n,) for n in range(13)]


def partition_count_cases(rng: random.Random) -> list[tuple]:
    return [(rng.randint(0, 15),) for _ in range(300)]


def partition_count_worst(n: int, rng: random.Random) -> list[tuple]:
    # value n // 8: the unmemoized recursion is exponential in the value, so
    # size n is bent down to keep it measurable at rank sizes
    return [(max(1, n // 8),)]


def longest_palindromic_subsequence_length_exhaustive() -> list[tuple]:
    # every string over {a, b} of length <= 7, plus a few 3-letter shapes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [("".join(p),) for length in range(8) for p in itertools.product("ab", repeat=length)]
    cases += [("bbbab",), ("abc",), ("abca",), ("racecar",)]
    return cases


def longest_palindromic_subsequence_length_cases(rng: random.Random) -> list[tuple]:
    # lengths <= 9: enumeration and the unmemoized recursion stay cheap
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [("".join(rng.choice("abc") for _ in range(rng.randint(0, 9))),) for _ in range(300)]


def longest_palindromic_subsequence_length_worst(n: int, rng: random.Random) -> list[tuple]:
    # all-distinct characters, length capped at 14: every pair of ends
    # mismatches, so the unmemoized recursion branches exponentially in
    # length; the length saturates where it stays measurable at rank sizes
    length = min(14, max(2, n // 8))
    return [("".join(chr(0x100 + i) for i in range(length)),)]


def search_sorted_matrix_worst(n: int, rng: random.Random) -> list[tuple]:
    # n x n with increasing entries, target in the last cell: the scan visits
    # all n^2 cells, the staircase walks one row and one column, O(n)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [([[r * n + c for c in range(n)] for r in range(n)], n * n - 1)]


def mode_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [([rng.randint(-5, 5) for _ in range(rng.randint(0, 25))],) for _ in range(300)]


def h_index_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [([rng.randint(0, 20) for _ in range(rng.randint(0, 25))],) for _ in range(300)]


def optimal_merge_cost_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        ([rng.randint(0, 20) for _ in range(rng.randint(0, OPTIMAL_MERGE_MAX_FILES))],)
        for _ in range(300)
    ]


def is_prime_cases(rng: random.Random) -> list[tuple]:
    return [(rng.randint(0, 1000),) for _ in range(300)]


def is_prime_worst(n: int, rng: random.Random) -> list[tuple]:
    # the largest prime below n*n: trial division to value-1 pays ~n^2 steps
    # on it, trial division to sqrt(value) pays ~n
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    v = n * n - 1
    while v > 1:
        d = 2
        prime = True
        while d * d <= v:
            if v % d == 0:
                prime = False
                break
            d += 1
        if prime:
            break
        v -= 1
    return [(v,)]


def discrete_log_cases(rng: random.Random) -> list[tuple]:
    # half the targets are powers of g (an answer exists), half any value near [0, p)
    cases = []
    for _ in range(200):
        p = rng.randint(2, 500)
        g = rng.randint(-5, p + 5)
        h = pow(g, rng.randint(0, p), p) if rng.random() < 0.5 else rng.randint(-2, p + 2)
        cases.append((g, h, p))
    return cases


def discrete_log_worst(n: int, rng: random.Random) -> list[tuple]:
    # h = 0 is never a power of the unit 2 mod an odd p ~ n*n: the scan pays all
    # p ~ n^2 steps, baby-step giant-step ~2n
    return [(2, 0, n * n | 1)]


def _rand_ints(rng: random.Random, lo: int, hi: int, size: int) -> list:
    # a random int list of length 0..size
    return [rng.randint(lo, hi) for _ in range(rng.randint(0, size))]


def remove_all_cases(rng: random.Random) -> list[tuple]:
    # mostly ints, sometimes NaN, True, a string or an unhashable list as an item or the target;
    # then lists dense in the target; then lists past the replacement's 256-item cutoff with
    # a few copies (in-place deletions) or many (one filtering pass), odd items included
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, 3, True, NAN, "a", UNHASHABLE, float("nan"))
    short = [
        ([rng.choice(pool) for _ in range(rng.randint(0, 12))], rng.choice(pool))
        for _ in range(300)
    ]
    dense = [
        ([rng.choice((0, 0, 1, True)) for _ in range(rng.randint(30, 90))], 0) for _ in range(40)
    ]
    long = [
        (rng.sample([x] * copies + [rng.choice(pool) for _ in range(260)], 260 + copies), x)
        for copies in (6, 12, 40, 70, 120, 200)
        for x in (0, True, NAN)
    ]
    return short + dense + long


def remove_all_worst(n: int, rng: random.Random) -> list[tuple]:
    # every item is the target: each remove shifts the whole tail; targets in the back half:
    # each `in` scans the front half first
    return [([0] * n, 0), ([1] * (n // 2) + [0] * (n - n // 2), 0)]


def first_positions_cases(rng: random.Random) -> list[tuple]:
    # int lists with repeats and absent queries, plus odd items (1 == True, NaN, str, unhashable)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, 3, 4, True, NAN, "a", UNHASHABLE)
    cases = []
    for _ in range(300):
        odd = rng.random() < 0.2
        pick = (lambda: rng.choice(pool)) if odd else (lambda: rng.randint(0, 6))
        cases.append(
            (
                [pick() for _ in range(rng.randint(0, 12))],
                [pick() for _ in range(rng.randint(0, 8))],
            )
        )
    # past the replacement's cutoff: 16+ items and 16+ queries, ints and strings
    for _ in range(40):
        pool2 = (0, 1, 2, 3, "a", "b") if rng.random() < 0.5 else tuple(range(30))
        a = [rng.choice(pool2) for _ in range(rng.randint(16, 40))]
        cases.append((a, [rng.choice(pool2 + (99,)) for _ in range(rng.randint(16, 40))]))
    return cases


def first_positions_worst(n: int, rng: random.Random) -> list[tuple]:
    # queries found at the far end, or absent: every lookup scans the list
    return [(list(range(n)), list(range(n - 1, -1, -1))), (list(range(n)), list(range(n, 2 * n)))]


def _distinct_chars(n: int) -> str:
    # n distinct characters (CJK block): rindex of each scans back past every later one
    return "".join(chr(CJK_BASE + i) for i in range(n))


def partition_labels_cases(rng: random.Random) -> list[tuple]:
    # short strings over a small alphabet, then strings past the replacement's
    # PARTITION_CUTOFF: few distinct characters (one rindex each) and many (one enumerate pass)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    short = [
        ("".join(rng.choice("abcdef") for _ in range(rng.randint(0, 20))),) for _ in range(300)
    ]
    m = PARTITION_CUTOFF + 8
    few = "".join(rng.choice("abcdefgh") for _ in range(m))
    tail = "".join(rng.choice("xyz") for _ in range(m))
    many = "".join(chr(CJK_BASE + rng.randrange(600)) for _ in range(m + 100))
    return short + [(few,), ("ab" + tail + "ba",), (many,), (_distinct_chars(m),)]


def partition_labels_worst(n: int, rng: random.Random) -> list[tuple]:
    # distinct and doubled characters: each rindex walks back to the char itself. rindex runs
    # in C and only loses past PARTITION_CUTOFF characters, so size n stands for
    # PARTITION_SCALE * n characters: every ranking size (from 250) is past the cutoff
    m = PARTITION_SCALE * n
    return [(_distinct_chars(m),), ("".join(c + c for c in _distinct_chars(m // 2)),)]


def long_int_cases(rng: random.Random) -> list[tuple]:
    # short int lists, then lists past the replacements' size cutoffs (up to 30 items)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    short = [(_rand_ints(rng, -5, 5, 14),) for _ in range(300)]
    return short + [([rng.randint(-5, 5) for _ in range(rng.randint(12, 30))],) for _ in range(40)]


def max_width_ramp_worst(n: int, rng: random.Random) -> list[tuple]:
    # strictly decreasing: no ramp wider than 0, every pair is compared
    return [(list(range(n, 0, -1)),)] + [(s,) for s in shapes(n, rng)]


def distinct_in_windows_cases(rng: random.Random) -> list[tuple]:
    # hashable items with 1 == True and NaN objects; k from 1 to past the end
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, 3, True, NAN, "a", float("nan"))
    cases = []
    for _ in range(300):
        a = [rng.choice(pool) for _ in range(rng.randint(0, 12))]
        cases.append((a, rng.randint(1, len(a) + 2)))
    # windows of 16+ items, 16+ of them: past the replacement's cutoff
    for _ in range(40):
        a = [rng.choice(pool + tuple(range(4, 30))) for _ in range(rng.randint(32, 70))]
        cases.append((a, rng.randint(16, len(a) - 15)))
    return cases


def anagram_starts_cases(rng: random.Random) -> list[tuple]:
    # texts over a small alphabet so anagram windows occur; patterns from empty to past the
    # text, then patterns of 16+ characters with 32+ windows (the replacement's cutoff)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    short = [
        (
            "".join(rng.choice("abc") for _ in range(rng.randint(0, 14))),
            "".join(rng.choice("abc") for _ in range(rng.randint(0, 5))),
        )
        for _ in range(300)
    ]
    long = [
        (
            "".join(rng.choice("ab") for _ in range(rng.randint(50, 70))),
            "".join(rng.choice("ab") for _ in range(rng.randint(16, 18))),
        )
        for _ in range(40)
    ]
    return short + long


def group_anagrams_cases(rng: random.Random) -> list[tuple]:
    # short words over a small alphabet so anagrams and repeats occur; lists of 0..10 words,
    # then 16..40 words (the replacement's cutoff)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        (
            [
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 3)))
                for _ in range(rng.randint(*sizes))
            ],
        )
        for sizes in [(0, 10)] * 300 + [(16, 40)] * 40
    ]


def kth_largest_cases(rng: random.Random) -> list[tuple]:
    # non-empty lists with ties, negatives, floats and 1 == True; any valid k
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        a = [rng.choice((rng.randint(-5, 5), 0.5, True)) for _ in range(rng.randint(1, 12))]
        cases.append((a, rng.randint(1, len(a))))
    # k >= 16: past the replacement's cutoff
    for _ in range(40):
        a = [rng.choice((rng.randint(-5, 5), 0.5, True)) for _ in range(rng.randint(16, 40))]
        cases.append((a, rng.randint(16, len(a))))
    return cases


def oracle_a352881(n):
    # k=x*y and d=x+y: return the k in [1, 10^n) maximizing the number of
    # divisors d of k*k with max(1, k*k//(10^n - k) + 1) <= d <= k
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    bc, bk, L = 0, None, 10**n
    for k in range(1, L):
        c, k2 = 0, k * k
        for d in range(max(1, k2 // (L - k) + 1), k + 1):
            if k2 % d == 0:
                c += 1
        if c > bc:
            bc, bk = c, k
    return bk


def oracle_digit_multiply(a, b, base):
    """Convert digit arrays to ints, multiply, convert back to base-'base' digits LSD-first."""
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    val_a = sum(d * (base**i) for i, d in enumerate(a))
    val_b = sum(d * (base**i) for i, d in enumerate(b))
    product = val_a * val_b
    if product == 0:
        return [0] * (len(a) + len(b))
    digits = []
    while product > 0:
        digits.append(product % base)
        product //= base
    while len(digits) < len(a) + len(b):
        digits.append(0)
    return digits


def oracle_trapping_rain_water(h):
    # water above bar i is min(tallest bar up to i, tallest bar from i) - h[i]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(min(max(h[: i + 1]), max(h[i:])) - h[i] for i in range(len(h)))


def oracle_min_window(s, t):
    # shortest window of s holding every character of t as often as t does, leftmost on a tie
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for width in range(len(t), len(s) + 1):
        for i in range(len(s) - width + 1):
            window = s[i : i + width]
            if all(window.count(c) >= t.count(c) for c in set(t)):
                return window
    return ""


def oracle_product_except_self(a):
    # entry i is the product of every other entry; 1 for the empty product
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [functools.reduce(operator.mul, a[:i] + a[i + 1 :], 1) for i in range(len(a))]


def oracle_candy(r):
    # child i gets 1 + the longer of the strictly rising runs reaching i from either side
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    total = 0
    for i in range(len(r)):
        left = 0
        while i - left > 0 and r[i - left - 1] < r[i - left]:
            left += 1
        right = 0
        while i + right + 1 < len(r) and r[i + right + 1] < r[i + right]:
            right += 1
        total += 1 + max(left, right)
    return total


def oracle_gas_station(gas, cost):
    # first start whose tank never goes negative on a full lap; -1 if none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(gas)
    for start in range(n):
        tank = 0
        for step in range(n):
            tank += gas[(start + step) % n] - cost[(start + step) % n]
            if tank < 0:
                break
        else:
            return start
    return -1


def oracle_rotate_array(a, k):
    # rotate right by k (left when k < 0): position i takes the entry k places before it
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [a[(i - k) % len(a)] for i in range(len(a))]


def oracle_merge_intervals(iv):
    # fuse closed intervals sharing a point until none do, ordered by start
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = [[x[0], x[1]] for x in iv]
    fused = True
    while fused:
        fused = False
        for i, j in itertools.combinations(range(len(out)), 2):
            if out[i][0] <= out[j][1] and out[j][0] <= out[i][1]:
                out[i] = [min(out[i][0], out[j][0]), max(out[i][1], out[j][1])]
                del out[j]
                fused = True
                break
    return sorted(out)


def oracle_jump_game(a):
    # is the last index reachable from index 0, jumping at most a[i] from i? True when empty
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    reach = [i == 0 for i in range(len(a))]
    for i in range(len(a)):
        for j in range(i + 1, min(len(a), i + a[i] + 1)):
            reach[j] = reach[j] or reach[i]
    return all(reach[-1:])


def oracle_longest_unique(s):
    # longest substring in which no character repeats
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (j - i for i in range(len(s)) for j in range(i, len(s) + 1) if len(set(s[i:j])) == j - i),
        default=0,
    )


def oracle_container_water(h):
    # best min(h[i], h[j]) * (j - i) over i < j; 0 without a pair
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(
        (min(h[i], h[j]) * (j - i) for i in range(len(h)) for j in range(i + 1, len(h))),
        default=0,
    )


def oracle_power_swap_pairs(n):
    # pairs 1 <= x < y <= n with x ** y == y ** x (mod n), by exact integer powers: n = 4 gives
    # only (2, 4)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(x**y % n == y**x % n for x in range(1, n + 1) for y in range(x + 1, n + 1))


def oracle_power_swap_ordered(n):
    # ordered pairs 1 <= x, y <= n with x ** y == y ** x (mod n), the diagonal included: n = 4
    # gives the four (x, x) and the two orders of (2, 4)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(x**y % n == y**x % n for x in range(1, n + 1) for y in range(1, n + 1))


def oracle_falling_path_sum(c):
    # one column per row, neighbouring rows in the same or a next column: the smallest
    # c[0][col0] + (c[1][col1] + (... + c[m-1][colm-1])). Right fold, so floats keep the
    # recursive form's rounding.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    rows, cols = len(c), len(c[0])
    best = math.inf
    for path in itertools.product(range(cols), repeat=rows):
        if any(abs(path[i + 1] - path[i]) > 1 for i in range(rows - 1)):
            continue
        total = 0
        for r in range(rows - 1, -1, -1):
            total = c[r][path[r]] + total
        if total < best:
            best = total
    return best


def tree_eval_exhaustive():
    # k = 2: every table on one internal node, five table kinds on every node of height 2
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    tables_2x2 = [[[a, b], [c, d]] for a, b, c, d in itertools.product((0, 1), repeat=4)]
    kinds = (tables_2x2[6], tables_2x2[1], tables_2x2[3], tables_2x2[5], tables_2x2[15])
    yield ([0], [])
    yield ([1], [])
    for leaves in itertools.product((0, 1), repeat=2):
        for table in tables_2x2:
            yield (list(leaves), [table])
    for leaves in itertools.product((0, 1), repeat=4):
        for trio in itertools.product(kinds, repeat=3):
            yield (list(leaves), list(trio))


def tree_eval_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        k = rng.randint(1, 4)
        count = 1 << rng.randint(0, 4)
        leaves = [rng.randrange(k) for _ in range(count)]
        tables = [
            [[rng.randrange(k) for _ in range(k)] for _ in range(k)] for _ in range(count - 1)
        ]
        cases.append((leaves, tables))
    return cases


def tree_eval_worst(n, rng):
    # n leaves rounded down to a power of two (at most 1024), every node xor
    count = 1 << min(max(n.bit_length() - 1, 0), 10)
    xor = [[0, 1], [1, 0]]
    return [([i % 2 for i in range(count)], [xor] * (count - 1))]


def clean_interpolation_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for p, max_len in ((3, 2), (5, 3), (7, 2)):
        for length in range(max_len + 1):
            for coeffs in itertools.product(range(p), repeat=length):
                for x in range(p):
                    for tau in range(p):
                        yield (list(coeffs), x, tau, p)


def clean_interpolation_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 101)
    cases = []
    for _ in range(200):
        p = rng.choice(primes)
        coeffs = [rng.randrange(p) for _ in range(rng.randint(0, p - 1))]
        cases.append((coeffs, rng.randrange(p), rng.randrange(p), p))
    return cases


def clean_interpolation_worst(n, rng):
    # quadfix false positive: a spec input generator: the trial divisions of the few
    # candidates up to the next prime.
    # the smallest odd prime above n + 1, so a degree n - 1 polynomial fits
    p = n + 2
    while p % 2 == 0 or any(p % d == 0 for d in range(3, int(p**0.5) + 1, 2)):
        p += 1
    return [([rng.randrange(p) for _ in range(n)], 3, 5, p)]


def clean_product_exhaustive():
    # Lemma 7's guard: t < P - 1 factors, over small odd primes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for p, max_len in ((3, 1), (5, 2), (7, 1)):
        for length in range(max_len + 1):
            for xs in itertools.product(range(p), repeat=length):
                for taus in itertools.product(range(p), repeat=length):
                    yield (list(xs), list(taus), p)


def clean_product_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    primes = (3, 5, 7, 11, 13, 17, 101)
    cases = []
    for _ in range(200):
        p = rng.choice(primes)
        length = rng.randint(0, p - 2)
        cases.append(
            (
                [rng.randrange(p) for _ in range(length)],
                [rng.randrange(p) for _ in range(length)],
                p,
            )
        )
    return cases


def clean_product_worst(n, rng):
    # quadfix false positive: a spec input generator: the trial divisions of the few
    # candidates up to the next prime.
    # the smallest odd prime above n + 1, so t = n factors fit Lemma 7's guard
    p = n + 2
    while p % 2 == 0 or any(p % d == 0 for d in range(3, int(p**0.5) + 1, 2)):
        p += 1
    return [([rng.randrange(p) for _ in range(n)], [rng.randrange(p) for _ in range(n)], p)]


def oracle_three_sum(a):
    # every value triple x <= y <= z from three distinct positions with
    # x + y + z == 0, each distinct value triple once; [] when there is
    # none. A value may repeat while its copies exist in a. The values of
    # a must be orderable.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    counts = {v: a.count(v) for v in set(a)}
    values = sorted(counts)
    return [
        (x, y, z)
        for i, x in enumerate(values)
        for y in values[i:]
        for z in values[values.index(y) :]
        # each value needs its own position, plus one for each equal neighbour
        if counts[x] >= 1 + (x == y) + (x == z)
        and (y == x or counts[y] >= 1 + (y == z))
        and x + y + z == 0
    ]


def three_sum_worst(n, rng):
    # every value distinct and positive (n // 4 of them, as the cubic references
    # halve n): no triple sums to 0, so the sort + two-pointer scan walks every
    # pair and the triple loop walks all C(n, 3) of them
    return [(list(range(1, n // 4 + 2)),)]


def oracle_rod_cutting(prices, n):
    # best revenue of a rod of total length n (n >= 0) cut into pieces, each
    # piece length k sold at prices[k - 1]; the empty rod sells for 0.
    # From the definition: max over compositions of n of the summed prices.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = [0]
    for total in range(1, n + 1):
        best.append(max(best[total - k] + prices[k - 1] for k in range(1, total + 1)))
    return best[n]


def rod_cutting_cases(rng: random.Random) -> list[tuple]:
    # prices 1..9 (positive, distinct enough to bite), n up to 12: both the
    # recursion and the DP stay inside the identify line budget
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        length = rng.randint(0, 12)
        prices = [rng.randint(1, 9) for _ in range(length)]
        cases.append((prices, rng.randint(0, length)))
    return cases


def rod_cutting_worst(n, rng):
    # prices that grow with the piece length, n rounded to the shape: the
    # naive-with-retry recursion is exponential in n, so the growth shape
    # halves it (as range_lcm_sum and right_triangle_count do for cubics)
    return [([1 + i * i for i in range(n // 2)], n // 2)]


def oracle_max_square_remainder(a):
    # the largest remainder of (a-1)^n + (a+1)^n over n >= 1 (Euler 120):
    # 3 gives 6, 5 gives 20, 7 gives 42; n = 1..2a + 1 covers the period
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max(((a - 1) ** n + (a + 1) ** n) % (a * a) for n in range(1, 2 * a + 2))


def oracle_triple_with_sum(n):
    # the lexicographically smallest integer right triangle a < b < c with perimeter n
    # (Euler 9): 12 gives (3, 4, 5), 1000 gives (200, 375, 425)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for a in range(1, n):
        for b in range(a + 1, n):
            c = n - a - b
            if c > b and a * a + b * b == c * c:
                return (a, b, c)
    return None


def oracle_abundant_sum_free(L):
    # how many k in 1..L are not the sum of two abundant numbers, an abundant number
    # having proper divisors that sum past it (Euler 23): 24 = 12 + 12 is the first
    # such sum, so 23 gives 23; 28123 gives 1456 and every larger number is a sum
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    abundant = [k for k in range(1, L + 1) if sum(d for d in range(1, k) if k % d == 0) > k]
    sums = {x + y for x in abundant for y in abundant if x + y <= L}
    return sum(1 for k in range(1, L + 1) if k not in sums)


def _mobius(m):
    # mu(m): 0 when a square divides m, else (-1)^k for k distinct prime factors
    k, factors, d = m, 0, 2
    while d * d <= k:
        if k % d == 0:
            k //= d
            if k % d == 0:
                return 0
            factors += 1
        d += 1
    if k > 1:
        factors += 1
    return -1 if factors % 2 else 1


def oracle_balanced_mobius_ranges(n):
    # the balance of every interval [a, b] with 2 <= a <= b <= n, summed: the numbers
    # with mu = +1 minus those with mu = -1 (Euler 464's PN(a, b)): 2 gives -1,
    # 10 gives -39
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(
        _mobius(m) for a in range(2, n + 1) for b in range(a, n + 1) for m in range(a, b + 1)
    )


def oracle_median_pairwise_product(a):
    # the median of all n^2 ordered-pair products a[i] * a[j] (i = j included,
    # both orders; items >= 0, the list non-empty): the upper middle when n^2
    # is even - [0, 1, 2, 3] gives 2, [1, 2, 3] gives 3 (Euler 793's M, whose
    # counts are always odd, keeps the same convention)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    products = [x * y for x in a for y in a]
    products.sort()
    return products[len(products) // 2]


def oracle_assignment_max(grid):
    # the largest total of one entry per row, all in distinct columns
    # (rows <= columns; Euler 345's max-cost assignment): [[3, 2], [3, 1]]
    # gives 5 (3 + 2), the greedy-by-row takes 3 + 1
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if not grid:
        return 0
    k = len(grid[0])
    m = len(grid)
    return max(sum(grid[i][p[i]] for i in range(m)) for p in itertools.permutations(range(k), m))


def oracle_hybrid_integer_count(n):
    # Euler 800's C(n): the number of p^q * q^p <= n over primes p < q;
    # C(800) = 2 (2^3 * 3^2 = 72 and 2^5 * 5^2 = 800); p^q * q^p grows in p,
    # so the inner scan stops at the first pair over n
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    count = 0
    q = 2
    while (1 << q) * q * q <= n:
        for p in range(2, q):
            if p**q * q**p > n:
                break
            if oracle_is_prime(p) and oracle_is_prime(q):
                count += 1
        q += 1
    return count


def oracle_longest_prime_run_sum(a, L):
    # the sum of the first longest run of consecutive items with a prime total <= L
    # (Euler 50): [2, 3, 5] with L = 10 gives 5 ([2, 3]; the whole run sums to the
    # composite 10), [0, 0, 2, 1] with L = 3 gives 3 (the whole run)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = None
    best_len = 0
    for i in range(len(a)):
        for k in range(1, len(a) - i + 1):
            total = sum(a[i : i + k])
            if total > L:
                break
            if k > best_len and oracle_is_prime(total):
                best_len = k
                best = total
    return best


def oracle_suffix_array(s):
    # start indices of the suffixes in lexicographic order: "banana" gives
    # [5, 3, 1, 0, 4, 2] (a, ana, anana, banana, na, nana); suffixes of one
    # string differ in length, so no two of them are equal
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sorted(range(len(s)), key=lambda i: s[i:])


def oracle_longest_repeating_substring(s):
    # the longest substring occurring at least twice, overlaps allowed, ties to
    # the lexicographically smallest: "banana" gives "ana" (positions 1 and 3),
    # "aa" gives "a", "aaa" gives "aa" (0 and 1 overlap)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = ""
    for i in range(len(s)):
        for k in range(1, len(s) - i + 1):
            sub = s[i : i + k]
            if s.find(sub, i + 1) != -1 and (
                len(sub) > len(best) or (len(sub) == len(best) and sub < best)
            ):
                best = sub
    return best


def oracle_longest_common_substring(a, b):
    # the longest string occurring in both, ties to the lexicographically
    # smallest: "abab" / "baba" gives "aba", "banana" / "ananas" gives "anana",
    # "abc" / "acb" gives "a"
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = ""
    for i in range(len(a)):
        for k in range(1, len(a) - i + 1):
            sub = a[i : i + k]
            if sub in b and (len(sub) > len(best) or (len(sub) == len(best) and sub < best)):
                best = sub
    return best


def oracle_wildcard_match(s, p):
    # "?" matches one character, "*" any run including the empty one, and the
    # whole of s must match: ("ab", "a?") is True, ("baa", "a*") is False
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    memo: dict[tuple[int, int], bool] = {}

    def match(i, j):
        if (i, j) in memo:
            return memo[(i, j)]
        if j == len(p):
            result = i == len(s)
        elif p[j] == "*":
            result = match(i, j + 1) or (i < len(s) and match(i + 1, j))
        else:
            result = i < len(s) and (p[j] == "?" or p[j] == s[i]) and match(i + 1, j + 1)
        memo[(i, j)] = result
        return result

    return match(0, 0)


def oracle_like_match(value, pattern):
    # SQL LIKE: "%" matches any run (newlines included), "_" one character,
    # everything else literal and case-insensitive; the whole value must match
    # and a non-str value matches nothing
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if not isinstance(value, str):
        return False
    memo: dict[tuple[int, int], bool] = {}

    def match(i, j):
        if (i, j) in memo:
            return memo[(i, j)]
        if j == len(pattern):
            result = i == len(value)
        elif pattern[j] == "%":
            result = match(i, j + 1) or (i < len(value) and match(i + 1, j))
        else:
            result = (
                i < len(value)
                and (pattern[j] == "_" or pattern[j].lower() == value[i].lower())
                and match(i + 1, j + 1)
            )
        memo[(i, j)] = result
        return result

    return match(0, 0)


def oracle_burrows_wheeler_transform(s):
    # the last column of the rotation matrix: the rotations sorted, ties
    # (periodic s) by rotation start index: "banana" gives "nnbaaa",
    # "baa" gives "baa" (order 1, 2, 0)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(s)
    order = sorted(range(n), key=lambda i: (s[i:] + s[:i], i))
    return "".join(s[i - 1] for i in order)


def oracle_inverse_bwt(t):
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    # the preimages of t are the rotations of one string: return the smallest
    # rotation, i.e. row 0 of the sorted-rotations table (the textbook inverse).
    # Only a real BWT has an inverse ("101" is none): there the LF walk and this
    # rebuild disagree, so the spec's inputs are forward images.
    if not t:
        return ""
    rows = [""] * len(t)
    for _ in range(len(t)):
        rows = sorted(t[i] + rows[i] for i in range(len(t)))
    return rows[0]


def oracle_run_length_encode(a):
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    # [count, value] runs in order: [1, 1, 1, 2, 3] gives [[3, 1], [1, 2], [1, 3]]
    out = []
    for x in a:
        if out and out[-1][1] == x:
            out[-1][0] += 1
        else:
            out.append([1, x])
    return out


def oracle_lcp_array(s):
    # longest common prefixes of adjacent suffix-array neighbours:
    # "banana" gives [1, 3, 0, 0, 2], "aaa" gives [1, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    sa = sorted(range(len(s)), key=lambda i: s[i:])
    out = []
    for pos in range(len(sa) - 1):
        a, b = sa[pos], sa[pos + 1]
        h = 0
        while a + h < len(s) and b + h < len(s) and s[a + h] == s[b + h]:
            h += 1
        out.append(h)
    return out


def oracle_multi_pattern_search(s, words):
    # every occurrence of every distinct non-empty pattern as a (start,
    # pattern) pair, sorted: ("aaa", ["aa"]) gives [(0, "aa"), (1, "aa")] (the
    # occurrences overlap); a pattern listed twice is one pattern
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sorted(
        (i, w) for w in set(words) for i in range(len(s) - len(w) + 1) if s.startswith(w, i)
    )


def oracle_weighted_sums(weights, values):
    # sum of weights[j] * values[j] over every prefix 0..i: [1, 2] and
    # [3, 4] gives [3, 11]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(weights[j] * values[j] for j in range(i + 1)) for i in range(len(weights))]


def weighted_sums_cases(rng: random.Random) -> list[tuple]:
    # equal-length pairs (a shorter values list makes the oracle raise)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        tuple(
            [rng.choice((-10, -1, 0, 3, True, 0.1, 0.7, 1e16)) for _ in range(n)] for _ in range(2)
        )
        for n in (rng.randint(0, 30) for _ in range(300))
    ]


def oracle_difference_array(n, updates):
    # materialise every range increment: out[i] += v for each update (l, r, v)
    # with l <= i < r; n <= 0 is the empty array
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = [0] * n
    for lo, hi, v in updates:
        for i in range(lo, hi):
            out[i] += v
    return out


def difference_array_cases(rng: random.Random) -> list[tuple]:
    # random n, then random valid ranges [l, r) over it with small values
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        n = rng.randint(0, 20)
        updates = []
        for _ in range(rng.randint(0, 10)):
            lo = rng.randint(0, n)
            updates.append([lo, rng.randint(lo, n), rng.randint(-10, 10)])
        cases.append((n, updates))
    return cases


def oracle_k_way_merge(rows):
    # every element of every sorted row, in one sorted sequence; ties keep
    # row order then position (sorted() is stable)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sorted([x for row in rows for x in row])


def k_way_merge_cases(rng: random.Random) -> list[tuple]:
    # sorted rows of small ints, bools and floats (comparable, no NaN)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        (
            [
                sorted(rng.choice((-3, 0, 1, 2, True, 0.5)) for _ in range(rng.randint(0, 5)))
                for _ in range(rng.randint(0, 6))
            ],
        )
        for _ in range(300)
    ]


def oracle_sum_over_subsets(weights):
    # f[mask] = sum of weights[sub] over every sub with sub & mask == sub
    # (sub a submask of mask): [1, 2, 3, 4] -> [1, 3, 4, 10]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(weights)
    out = []
    for mask in range(n):
        total = 0
        sub = mask
        while True:
            total += weights[sub]
            if sub == 0:
                break
            sub = (sub - 1) & mask
        out.append(total)
    return out


def sum_over_subsets_cases(rng: random.Random) -> list[tuple]:
    # lengths 0..20, mixed small ints, bools and floats
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        ([rng.choice((-10, -1, 0, 3, True, 0.5, 0.1)) for _ in range(rng.randint(0, 20))],)
        for _ in range(300)
    ]


def oracle_max_points_on_line(points):
    # the largest number of points on one line: every pair of distinct points
    # defines a line, every point is tested against it by the cross product;
    # duplicates of one point all lie on any line through it
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            (x1, y1), (x2, y2) = points[i], points[j]
            if (x1, y1) == (x2, y2):
                continue
            count = sum(1 for x, y in points if (x2 - x1) * (y - y1) == (y2 - y1) * (x - x1))
            best = max(best, count)
    same = max((sum(1 for q in points if q == p) for p in points), default=0)
    return max(best, same)


def max_points_on_line_cases(rng: random.Random) -> list[tuple]:
    # small grids (collinearity is frequent) plus wider coordinates
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        (
            [
                (rng.randint(-3, 3), rng.randint(-3, 3))
                if rng.random() < 0.7
                else (rng.randint(-20, 20), rng.randint(-20, 20))
                for _ in range(rng.randint(0, 12))
            ],
        )
        for _ in range(300)
    ]


def oracle_coin_change_ways(coins, amount):
    # number of multisets of coins summing to amount: choose how many of each
    # coin, in order, recursively; 1 for amount 0 (the empty multiset)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if amount < 0:
        return 0
    cs = []  # a denomination listed twice is one denomination
    for c in coins:
        if c not in cs:
            cs.append(c)

    @functools.cache
    def ways(i, rest):
        if i == len(cs):
            return 1 if rest == 0 else 0
        c = cs[i]
        return sum(ways(i + 1, rest - k * c) for k in range(rest // c + 1))

    return ways(0, amount)


def coin_change_ways_cases(rng: random.Random) -> list[tuple]:
    # positive denominations, amounts small enough for the recursive oracle
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        ([rng.randint(1, 10) for _ in range(rng.randint(0, 5))], rng.randint(0, 40))
        for _ in range(300)
    ]


def oracle_stock_k_transactions(prices, k):
    # best profit with at most k buy-then-sell rounds, one share at a time:
    # each day skip it, buy (flat, rounds left) or sell (holding)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(prices)
    if k <= 0 or n < 2:
        return 0

    @functools.cache
    def go(i, left, held):
        if i == n:
            return 0 if not held else -float("inf")  # no selling after the end
        best = go(i + 1, left, held)  # skip the day
        if held:
            best = max(best, prices[i] + go(i + 1, left - 1, False))
        elif left > 0:
            best = max(best, -prices[i] + go(i + 1, left, True))
        return best

    return go(0, k, False)


def stock_k_transactions_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        ([rng.randint(0, 20) for _ in range(rng.randint(0, 20))], rng.randint(0, 6))
        for _ in range(300)
    ]


def oracle_min_jumps(a):
    # fewest jumps from index 0 to n - 1, a[i] the farthest jump from i, by
    # BFS whose levels are the jump counts; -1 when unreachable, 0 below 2 positions
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    dist = [-1] * n
    if n:
        dist[0] = 0
    queue = [0] if n else []
    for i in queue:
        for j in range(i + 1, min(n, i + a[i] + 1)):
            if dist[j] < 0:
                dist[j] = dist[i] + 1
                queue.append(j)
    return dist[n - 1] if n else 0


def oracle_longest_common_prefix(words):
    # the longest prefix shared by every word: pairwise narrowing, "" for none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if not words:
        return ""
    prefix = words[0]
    for w in words[1:]:
        k = 0
        while k < len(prefix) and k < len(w) and prefix[k] == w[k]:
            k += 1
        prefix = prefix[:k]
    return prefix


def oracle_count_palindromic_substrings(s):
    # palindromic substrings, occurrences: every centre expanded outwards
    # ("aaa" -> 6: a, a, a, aa, aa, aaa)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    total = 0
    n = len(s)
    for c in range(n):
        lo, hi = c, c
        while lo >= 0 and hi < n and s[lo] == s[hi]:
            total += 1
            lo -= 1
            hi += 1
        lo, hi = c - 1, c
        while lo >= 0 and hi < n and s[lo] == s[hi]:
            total += 1
            lo -= 1
            hi += 1
    return total


def longest_common_prefix_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        (
            [
                "".join(rng.choice("ab") for _ in range(rng.randint(0, 3)))
                for _ in range(rng.randint(0, 5))
            ],
        )
        for _ in range(300)
    ]


def count_palindromic_substrings_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [("".join(rng.choice("abc") for _ in range(rng.randint(0, 20))),) for _ in range(300)]


def oracle_topological_order(adj):
    # the lexicographically smallest order with every edge u -> v forward is the
    # smallest valid permutation; a cyclic graph has none
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    best = None
    for perm in itertools.permutations(range(n)):
        pos = [0] * n
        for i, v in enumerate(perm):
            pos[v] = i
        if all(pos[u] < pos[v] for u in range(n) for v in adj[u]) and (best is None or perm < best):
            best = perm
    return list(best) if best is not None else []


def topological_order_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(200):
        n = rng.randint(0, 6)
        adj: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if rng.random() < 0.25:
                    adj[u].append(v)
        cases.append((adj,))
    return cases


def oracle_decode_string(s):
    # k[encoded] repeats encoded k times, brackets nest, digits are read as a
    # whole number; characters without a bracket are kept
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def parse(i):
        out = []
        num = 0
        while i < len(s):
            ch = s[i]
            if ch.isdigit():
                num = num * 10 + int(ch)
                i += 1
            elif ch == "[":
                sub, i = parse(i + 1)
                out.append(sub * num)
                num = 0
            elif ch == "]":
                return "".join(out), i + 1
            else:
                out.append(ch)
                i += 1
        return "".join(out), i

    return parse(0)[0]


def encoded_strings(depth):
    # a small grammar: letters and k[...] groups nested up to depth
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    if depth == 0:
        return ["", "a", "b", "ab"]
    inner = encoded_strings(depth - 1)
    out = list(inner)
    for k in (1, 2, 3, 12):
        for x in inner:
            out.append(f"{k}[{x}]")
            out.append(f"a{k}[{x}]b")
    return out


def decode_string_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator: the strings nest at most 3 deep.
    def gen(depth):
        # quadfix false positive: a spec input generator: the depth is a small constant and the
        # calls are the nodes of the tree it returns.
        if depth == 0 or rng.random() < 0.4:
            return "".join(rng.choice("ab") for _ in range(rng.randint(0, 3)))
        return "".join(
            rng.choice(["a", "b", f"{rng.randint(1, 12)}[{gen(depth - 1)}]"])
            for _ in range(rng.randint(1, 3))
        )

    return [(gen(rng.randint(0, 3)),) for _ in range(200)]


def oracle_max_xor_subset(a):
    # the largest xor of any subset: every mask enumerated, 0 for the empty one
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = 0
    for mask in range(1 << len(a)):
        total = 0
        for i, x in enumerate(a):
            if mask >> i & 1:
                total ^= x
        if total > best:
            best = total
    return best


def max_xor_subset_cases(rng: random.Random) -> list[tuple]:
    # short lists: the subset oracle is 2^n
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [([rng.randint(0, 31) for _ in range(rng.randint(0, 10))],) for _ in range(300)]


def oracle_median_two_sorted(a, b):
    # the lower median of two sorted lists merged: index (n + m - 1) // 2 of the
    # sorted concatenation, None when both are empty
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    merged = sorted([*a, *b])
    return merged[(len(merged) - 1) // 2] if merged else None


def oracle_dijkstra(adj):
    # shortest distances from node 0: edges adj[u] = [[v, weight], ...], weight
    # >= 0; -1 for unreachable nodes. Relaxed to a fixed point (Bellman-Ford).
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    dist: list[int | None] = [None] * n
    if n:
        dist[0] = 0
    for _ in range(n):
        for u in range(n):
            if dist[u] is None:
                continue
            for v, w in adj[u]:
                if dist[v] is None or dist[u] + w < dist[v]:
                    dist[v] = dist[u] + w
    return [-1 if d is None else d for d in dist]


def oracle_bfs_distances(adj):
    # shortest number of edges from node 0 to every node, -1 when unreachable;
    # adj[u] lists u's successors. Relaxed to a fixed point.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    dist: list[int | None] = [None] * n
    if n:
        dist[0] = 0
    for _ in range(n):
        for u in range(n):
            du = dist[u]
            if du is None:
                continue
            for v in adj[u]:
                if dist[v] is None or du + 1 < dist[v]:
                    dist[v] = du + 1
    return [-1 if d is None else d for d in dist]


def dijkstra_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(200):
        n = rng.randint(0, 6)
        adj = [
            [[rng.randrange(n), rng.randint(0, 9)] for _ in range(rng.randint(0, 3))] if n else []
            for _ in range(n)
        ]
        cases.append((adj,))
    return cases


def bfs_distances_exhaustive() -> Iterable[tuple]:
    # every directed graph on n <= 3 nodes, each row a list of up to 2 successors
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(4):
        rows = list(lists(tuple(range(n)), 0, 2))
        for adj in itertools.product(rows, repeat=n):
            yield (list(adj),)


def bfs_distances_cases(rng: random.Random) -> list[tuple]:
    # directed graphs with duplicates, self loops and unreachable nodes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        n = rng.randint(0, 25)
        adj: list[list[int]] = [[] for _ in range(n)]
        for _ in range(rng.randint(0, n * 3) if n else 0):
            adj[rng.randrange(n)].append(rng.randrange(n))
        cases.append((adj,))
    return cases


def like_match_exhaustive() -> Iterable[tuple]:
    # every string of length <= 4 over {a, A} against every pattern of length
    # <= 3 over {a, A, %, _}, plus a few non-str values
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    values = ["".join(s) for n in range(5) for s in itertools.product("aA", repeat=n)]
    patterns = ["".join(p) for m in range(4) for p in itertools.product("aA%_", repeat=m)]
    for value in values:
        for pattern in patterns:
            yield (value, pattern)
    for item in (None, 0, True, ["a"], ("a",)):
        for pattern in ("", "%", "_", "a%", "%_"):
            yield (item, pattern)


def like_match_cases(rng: random.Random) -> list[tuple]:
    # random strings and patterns over case and wildcards, then long runs
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [
        (
            "".join(rng.choice("abcABC\n") for _ in range(rng.randint(0, 16))),
            "".join(rng.choice("abcABC%_") for _ in range(rng.randint(0, 10))),
        )
        for _ in range(300)
    ]
    cases += [
        ("a" * rng.randint(20, 80), "a" * 5 + "%" + "a" * 5),
        ("a" * rng.randint(20, 80), "%a" * 5),
    ]
    return cases


def oracle_spiral_diagonal_sum(n):
    # both diagonals of the n x n number spiral (1 at the centre, 2 to its
    # right, ...), the centre counted once: n = 3 gives 1 + 3 + 5 + 7 + 9 = 25,
    # n = 2 gives 4 + 2 + 1 + 3 = 10 (no shared centre). n <= 0 is empty.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if n <= 0:
        return 0
    grid = [[0] * n for _ in range(n)]
    x = y = 0
    dx, dy = 1, 0
    for value in range(n * n, 0, -1):
        grid[x][y] = value
        nx, ny = x + dx, y + dy
        if 0 <= nx < n and 0 <= ny < n and grid[nx][ny] == 0:
            x, y = nx, ny
        else:
            dx, dy = -dy, dx
            x, y = x + dx, y + dy
    total = 0
    for i in range(n):
        total += grid[i][i] + grid[i][n - 1 - i]
    if n % 2 == 1:
        total -= grid[n // 2][n // 2]
    return total


def spiral_diagonal_sum_cases(rng: random.Random) -> list[tuple]:
    # sizes across the odd/even boundary, plus larger ones for the ring count
    return [(rng.randint(0, 40),) for _ in range(200)]


def oracle_proper_divisors(n):
    # divisors of n below n, ascending (n <= 1 has none): 12 gives [1, 2, 3, 4, 6]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [d for d in range(1, n) if n % d == 0]


def proper_divisors_cases(rng: random.Random) -> list[tuple]:
    # small ints, perfect squares, primes and a few large values
    values = [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 25, 36, 49, 97, 100, 121, 128]
    return [(v,) for v in values] + [(rng.randint(-5, 400),) for _ in range(200)]


def oracle_multiplicative_order(a, n):
    # smallest k >= 1 with a^k == 1 (mod n), None when a is not a unit
    # (gcd(a, n) != 1) or n < 1; n = 1 is the trivial group, order 1:
    # (2, 7) gives 3 (2, 4, 1), (2, 6) gives None
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if n < 1 or math.gcd(a, n) != 1:
        return None
    if n == 1:
        return 1
    k = 1
    x = a % n
    while x != 1:
        x = x * a % n
        k += 1
    return k


def multiplicative_order_cases(rng: random.Random) -> list[tuple]:
    # units and non-units, odd and even moduli, primes and prime powers
    fixed = [
        (1, 1),
        (0, 1),
        (1, 2),
        (2, 3),
        (2, 4),
        (3, 4),
        (2, 6),
        (2, 7),
        (2, 8),
        (3, 9),
        (10, 21),
    ]
    return fixed + [(rng.randint(-20, 20), rng.randint(1, 200)) for _ in range(200)]


def oracle_count_smaller_after(a):
    # for each i, how many later items are strictly smaller: [3, 1, 2, 1] gives
    # [3, 0, 0, 0] (3 beats 1, 2, 1; the equal 1 later does not count)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(1 for j in range(i + 1, len(a)) if a[j] < a[i]) for i in range(len(a))]


def oracle_running_median(a):
    # median of every prefix: the middle item of the sorted prefix, or the mean of
    # the two middle items when its length is even: [3, 1, 2] gives [3, 2.0, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for i in range(len(a)):
        s = sorted(a[: i + 1])
        m = len(s) // 2
        out.append(s[m] if len(s) % 2 else (s[m - 1] + s[m]) / 2)
    return out


def oracle_range_sum_queries(a, queries):
    # one sum per (l, r) query over a[l:r], Python slice rules included
    # (negative and out-of-range bounds): [1, 2, 3] with [(0, 2), (-1, 5)] gives [3, 3]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return [sum(a[lo:hi]) for lo, hi in queries]


def range_sum_queries_cases(rng: random.Random) -> list[tuple]:
    # short lists, bounds past both ends, bools among the items
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        n = rng.randint(0, 12)
        a = [rng.choice((-3, -1, 0, 1, 2, 5, True, False)) for _ in range(n)]
        queries = [
            (rng.randint(-n - 2, n + 2), rng.randint(-n - 2, n + 2))
            for _ in range(rng.randint(0, 3 * n + 2))
        ]
        cases.append((a, queries))
    return cases


def oracle_maximal_rectangle(grid):
    # area of the largest axis-aligned rectangle whose cells are all == 1;
    # every (top, bottom, left, right) is checked cell by cell:
    # [[1, 1], [1, 0]] gives 2, [] and [[]] give 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    rows = len(grid)
    cols = len(grid[0]) if rows else 0
    best = 0
    for top, bottom in itertools.combinations_with_replacement(range(rows), 2):
        for left, right in itertools.combinations_with_replacement(range(cols), 2):
            cells = (grid[i][j] for i in range(top, bottom + 1) for j in range(left, right + 1))
            if all(c == 1 for c in cells):
                best = max(best, (bottom - top + 1) * (right - left + 1))
    return best


def maximal_rectangle_exhaustive() -> list[tuple]:
    # every 0/1 grid up to 3 x 3, plus the empty grid and an empty row
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [([],), ([[]],)]
    for rows in range(1, 4):
        for cols in range(1, 4):
            for bits in itertools.product((0, 1), repeat=rows * cols):
                cases.append(([list(bits[r * cols : (r + 1) * cols]) for r in range(rows)],))
    return cases


def maximal_rectangle_cases(rng: random.Random) -> list[tuple]:
    # mostly-filled grids up to 6 x 6, with True and 2 standing in for cells
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        rows = rng.randint(1, 6)
        cols = rng.randint(1, 6)
        cells = (0, 1, 1, 1, True, 2)
        cases.append(([[rng.choice(cells) for _ in range(cols)] for _ in range(rows)],))
    return cases


def oracle_subarray_xor_k(a, k):
    # number of non-empty contiguous runs whose XOR is k:
    # [1, 2, 3] with k = 3 gives 2 ([1, 2] and [3]), with k = 0 gives 1 ([1, 2, 3])
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    return sum(
        functools.reduce(operator.xor, a[i:j], 0) == k
        for i in range(n)
        for j in range(i + 1, n + 1)
    )


def oracle_longest_valid_parentheses(s):
    # length of the longest substring made only of '(' and ')' that is balanced
    # and never closes more than it opened: "(()" gives 2, ")()())" gives 4
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def balanced(t):
        depth = 0
        for c in t:
            if c != "(" and c != ")":
                return False
            depth += 1 if c == "(" else -1
            if depth < 0:
                return False
        return depth == 0

    n = len(s)
    return max((j - i for i in range(n) for j in range(i, n + 1) if balanced(s[i:j])), default=0)


def oracle_celebrity(knows):
    # the person c that knows nobody else and that everybody else knows, by
    # knows[i][j] truthiness; -1 if none (at most one can exist):
    # [[0, 0], [1, 0]] gives 0, [[0, 1], [1, 0]] gives -1, [[0]] gives 0
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(knows)
    for c in range(n):
        if all(not knows[c][j] and knows[j][c] for j in range(n) if j != c):
            return c
    return -1


def celebrity_exhaustive() -> list[tuple]:
    # every 0/1 matrix up to 3 x 3 (the diagonal included: it is ignored)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for n in range(4):
        for bits in itertools.product((0, 1), repeat=n * n):
            cases.append(([list(bits[i * n : (i + 1) * n]) for i in range(n)],))
    return cases


def celebrity_cases(rng: random.Random) -> list[tuple]:
    # a planted celebrity in most matrices, sometimes broken by one flipped cell
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        n = rng.randint(1, 8)
        knows = [[rng.random() < 0.5 for _ in range(n)] for _ in range(n)]
        c = rng.randrange(n)
        for j in range(n):
            knows[c][j] = False
            knows[j][c] = j != c
        if rng.random() < 0.3:
            i, j = rng.randrange(n), rng.randrange(n)
            knows[i][j] = not knows[i][j]
        cases.append((knows,))
    return cases


def celebrity_worst(n: int, rng: random.Random) -> list[tuple]:
    # knows[i][j] = i < j: candidate c passes every j < c before failing, so the
    # all-pairs check reads ~n^2 / 2 cells; the last person is the celebrity
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [([[i < j for j in range(n)] for i in range(n)],)]


def oracle_four_sum_count(a, b, c, d):
    # number of index tuples (i, j, k, l) with a[i] + b[j] + c[k] + d[l] == 0:
    # [1, -1], [0], [0], [-1, 1] gives 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(1 for t in itertools.product(a, b, c, d) if t[0] + t[1] + t[2] + t[3] == 0)


def four_sum_count_cases(rng: random.Random) -> list[tuple]:
    # four short lists over a small range, so sums of zero are common
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    def side():
        return [rng.choice((-2, -1, 0, 1, 2, True)) for _ in range(rng.randint(0, 5))]

    return [(side(), side(), side(), side()) for _ in range(300)]


def four_sum_count_worst(n: int, rng: random.Random) -> list[tuple]:
    # four lists of ~sqrt(n) items: the quadruple scan is ~n^2, the pair table ~n
    m = max(2, math.isqrt(n))
    side = list(range(-(m // 2), m - m // 2))
    return [(side, side, side, side)]


def oracle_auc(scores, labels):
    # ROC AUC from the definition: one comparison per (positive, negative)
    # pair, P(pos > neg) plus half the ties; None without both classes. A NaN
    # score wins and ties nothing (NaN comparisons are all False):
    # ([1, 0], [1, 0]) gives 1.0, ([0, 0], [1, 0]) gives 0.5
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    pos = [s for s, y in zip(scores, labels, strict=False) if y]
    neg = [s for s, y in zip(scores, labels, strict=False) if not y]
    if not pos or not neg:
        return None
    wins = sum((p > q) + 0.5 * (p == q) for p in pos for q in neg)
    return wins / (len(pos) * len(neg))


def auc_cases(rng: random.Random) -> list[tuple]:
    # ties, int/float/bool mixes, a shared and a fresh NaN, one-class ends
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, 0.5, 1.5, True, NAN, float("nan"), -1.0)
    cases = []
    for _ in range(300):
        n = rng.randint(0, 10)
        scores = [rng.choice(pool) for _ in range(n)]
        end = rng.random()
        if end < 0.2:
            labels = [1] * n
        elif end < 0.4:
            labels = [0] * n
        else:
            labels = [rng.randint(0, 1) for _ in range(n)]
        cases.append((scores, labels))
    return cases


def oracle_drop_columns(rows, columns):
    # every row with the 0-based positions in columns removed; an index
    # outside the row (negative or too large) removes nothing, a repeated
    # index removes once: (["abc", "de"], [1]) gives ["ac", "d"]
    drop = set(columns)
    return ["".join(ch for i, ch in enumerate(row) if i not in drop) for row in rows]


def drop_columns_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    rows_pool = ["", "a", "ab", "baa", "abc"]
    columns_pool: tuple[list[int], ...] = ([], [0], [1], [0, 1], [2, 0], [-1], [9], [1, 1])
    for k in range(3):
        for rows in itertools.product(rows_pool, repeat=k):
            for columns in columns_pool:
                yield (list(rows), list(columns))


def drop_columns_cases(rng: random.Random) -> list[tuple]:
    # ragged rows, empty rows, and columns empty, repeated or out of range
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        rows = [
            "".join(rng.choice("abc") for _ in range(rng.randint(0, 8)))
            for _ in range(rng.randint(0, 4))
        ]
        columns = [rng.randint(-3, 10) for _ in range(rng.randint(0, 8))]
        cases.append((rows, columns))
    return cases


def oracle_benjamini_hochberg(p):
    # q_i = min over values x >= p_i of x * m / (# values <= x), capped at 1:
    # each p scaled by m / its rank and made monotone from the largest down,
    # in input order; [0.01, 0.04, 0.03] gives [0.03, 0.04, 0.04]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    m = len(p)
    out = []
    for pi in p:
        best = 1.0
        for x in p:
            if x >= pi:
                rank = sum(1 for y in p if y <= x)
                best = min(best, x * m / rank)
        out.append(best)
    return out


def benjamini_hochberg_cases(rng: random.Random) -> list[tuple]:
    # p-values with many repeats (ties), exact 0 and 1, empty and long lists
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0.0, 0.01, 0.02, 0.03, 0.05, 0.1, 0.25, 0.5, 0.9, 1.0)
    return [([rng.choice(pool) for _ in range(rng.randint(0, 20))],) for _ in range(300)]


def oracle_max_bipartite_matching(adj):
    # largest number of left nodes matched to distinct right neighbours,
    # from the definition: every left node is matched to one free neighbour
    # or left out, every possibility tried; ([[0, 1], [0]],) gives 2
    def best(i, used):
        # quadfix false positive: part of the oracle above: the brute-force reference
        # definition by design.
        if i == len(adj):
            return 0
        top = best(i + 1, used)
        for r in adj[i]:
            if r not in used:
                top = max(top, 1 + best(i + 1, used | {r}))
        return top

    return best(0, frozenset())


def matching_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n_left in range(4):
        for n_right in range(4):
            rows = [
                list(c)
                for k in range(n_right + 1)
                for c in itertools.combinations(range(n_right), k)
            ]
            for adj in itertools.product(rows, repeat=n_left):
                yield ([list(row) for row in adj],)


def matching_cases(rng: random.Random) -> list[tuple]:
    # dense and sparse graphs, isolated nodes, empty sides
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(150):
        n_left = rng.randint(0, 8)
        n_right = rng.randint(0, 6)
        adj = []
        for _left in range(n_left):
            row = (
                sorted({rng.randrange(n_right) for _ in range(rng.randint(0, 4))})
                if n_right
                else []
            )
            adj.append(row)
        cases.append((adj,))
    return cases


def oracle_matrix_trace(m):
    # sum of the main diagonal from the definition: every cell (i, j) with
    # i == j, rows too short to reach the diagonal add nothing; summed in row
    # order with + (not sum(), which compensates floats): [[1, 2], [3, 4]] gives 5
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    total = 0
    for i, row in enumerate(m):
        for j, v in enumerate(row):
            if i == j:
                total += v
    return total


def matrix_trace_cases(rng: random.Random) -> list[tuple]:
    # rectangles and ragged rows of ints, bools and floats whose order matters
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-9, -1, 0, 1, 2, 9, True, False, 0.1, 0.2, 0.7, -0.0)
    cases = []
    for _ in range(300):
        rows = rng.randint(0, 6)
        width = rng.randint(0, 6)
        ragged = rng.random() < 0.3
        cases.append(
            (
                [
                    [rng.choice(pool) for _ in range(rng.randint(0, 6) if ragged else width)]
                    for _ in range(rows)
                ],
            )
        )
    return cases


def oracle_set_matrix_zeroes(m):
    # a copy where cell (i, j) is 0 when row i or column j of the input holds a
    # cell == 0 (False and 0.0 count, NaN does not); the input is unchanged:
    # [[0, 1], [1, 1]] gives [[0, 0], [0, 1]]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for row in m:
        new = []
        for j, v in enumerate(row):
            in_row = any(x == 0 for x in row)
            in_col = any(len(r) > j and r[j] == 0 for r in m)
            new.append(0 if in_row or in_col else v)
        out.append(new)
    return out


def set_matrix_zeroes_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for rows in range(4):
        for cols in range(4):
            if rows * cols <= 6:
                yield from ((g,) for g in rect_matrices((0, 1, 2), rows, cols))


def set_matrix_zeroes_cases(rng: random.Random) -> list[tuple]:
    # ragged rows; zeros as 0, 0.0, -0.0 and False; NaN and unhashable cells
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, -1, 0.0, -0.0, False, True, 0.5, NAN, UNHASHABLE, "0")
    cases = []
    for _ in range(300):
        rows = rng.randint(0, 6)
        width = rng.randint(0, 6)
        ragged = rng.random() < 0.3
        grid = [
            [rng.choice(pool) for _ in range(rng.randint(0, 6) if ragged else width)]
            for _ in range(rows)
        ]
        cases.append((grid,))
    return cases


def oracle_submatrix_sum_k(m, k):
    # number of non-empty rectangles (rows top..bottom, columns left..right)
    # whose cells sum to k, every rectangle summed from scratch; the matrix is
    # rectangular: ([[1, -1], [-1, 1]], 0) gives 5 (two rows, two columns, the whole)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    rows = len(m)
    cols = len(m[0]) if rows else 0
    count = 0
    for top in range(rows):
        for bottom in range(top, rows):
            for left in range(cols):
                for right in range(left, cols):
                    cells = (
                        m[i][j] for i in range(top, bottom + 1) for j in range(left, right + 1)
                    )
                    count += sum(cells) == k
    return count


def submatrix_sum_k_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for rows in range(4):
        for cols in range(4):
            if rows * cols <= 4:
                for g in rect_matrices((-1, 0, 1), rows, cols):
                    yield from ((g, k) for k in (-1, 0, 1, 2))


def submatrix_sum_k_cases(rng: random.Random) -> list[tuple]:
    # wide, tall and square rectangles of small ints and bools, k ints or a bool
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-2, -1, 0, 1, 2, 3, True, False)
    cases = []
    for _ in range(200):
        rows, cols = rng.randint(0, 6), rng.randint(0, 6)
        grid = [[rng.choice(pool) for _ in range(cols)] for _ in range(rows)]
        cases.append((grid, rng.choice((-2, -1, 0, 1, 2, 3, 4, True))))
    return cases


def oracle_matrix_power(a, k):
    # A^k for a square matrix and k >= 0 from the definition: the identity
    # multiplied by A, k times; k = 0 gives the identity:
    # ([[1, 1], [1, 0]], 5) gives [[8, 5], [5, 3]] (Fibonacci F6, F5, F4)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    r = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(k):
        r = [[sum(r[i][t] * a[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
    return r


def matrix_power_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    mats = [[], *square_matrices((-1, 0, 2), 1), *square_matrices((0, 1), 2)]
    return ((a, k) for a in mats for k in range(5))


def matrix_power_cases(rng: random.Random) -> list[tuple]:
    # square int matrices up to 4 x 4 with a few bool cells, exponents to 12
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-3, -2, -1, 0, 1, 2, 3, True, False)
    cases = []
    for _ in range(150):
        n = rng.randint(0, 4)
        a = [[rng.choice(pool) for _ in range(n)] for _ in range(n)]
        cases.append((a, rng.randint(0, 12)))
    return cases


DET_DIM_SHIFT = 4  # determinant worst model: dimension n.bit_length() - 4 (n = 400 gives 5)


def oracle_determinant(a):
    # det A from the Leibniz formula: the sum over every permutation p of
    # sign(p) * a[0][p[0]] * ... * a[n-1][p[n-1]], the sign from the inversion
    # count; the empty matrix gives 1 (the empty product):
    # [[1, 2], [3, 4]] gives 1*4 - 2*3 = -2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    total = 0
    for p in itertools.permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        term = -1 if inversions % 2 else 1
        for i in range(n):
            term *= a[i][p[i]]
        total += term
    return total


def determinant_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    mats = [[], *square_matrices((-2, -1, 0, 1, 2), 1), *square_matrices((-1, 0, 1, 2), 2)]
    return ((a,) for a in mats + square_matrices((0, 1), 3))


def determinant_cases(rng: random.Random) -> list[tuple]:
    # square int matrices up to 5 x 5, zero-heavy (pivots to search), a few bools
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-3, -2, -1, 0, 0, 0, 1, 2, 3, True, False)
    cases = []
    for _ in range(150):
        n = rng.randint(0, 5)
        cases.append(([[rng.choice(pool) for _ in range(n)] for _ in range(n)],))
    return cases


def determinant_worst(n: int, rng: random.Random) -> list[tuple]:
    # the Leibniz sum has d! terms: the dimension grows with log n to stay runnable
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [(random_matrix(max(n.bit_length() - DET_DIM_SHIFT, 1), rng),)]


LSOLVE_DIM_SHIFT = 5  # linear_solve worst model: d + 1 Leibniz sums, one dimension less


def oracle_linear_solve(a, b):
    # x of A x = b by Cramer's rule: x_i = det(A_i) / det(A), A_i being A with
    # column i replaced by b; None when det(A) = 0 (no unique solution):
    # ([[2, 1], [1, 3]], [3, 5]) gives [4/5, 7/5]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    d = oracle_determinant(a)
    if d == 0:
        return None
    return [
        Fraction(oracle_determinant([r[:i] + [b[k]] + r[i + 1 :] for k, r in enumerate(a)]), d)
        for i in range(len(a))
    ]


def linear_solve_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [([], [])]
    cases += [(a, list(b)) for a in square_matrices((-1, 0, 2), 1) for b in ((-1,), (0,), (3,))]
    rhs = list(itertools.product((-1, 0, 2), repeat=2))
    cases += [(a, list(b)) for a in square_matrices((-1, 0, 1, 2), 2) for b in rhs]
    return cases


def linear_solve_cases(rng: random.Random) -> list[tuple]:
    # square int systems up to 4 x 4, zero-heavy (pivots to search, singular ones), a few bools
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-3, -2, -1, 0, 0, 0, 1, 2, 3, True, False)
    cases = []
    for _ in range(150):
        n = rng.randint(0, 4)
        a = [[rng.choice(pool) for _ in range(n)] for _ in range(n)]
        cases.append((a, [rng.choice(pool) for _ in range(n)]))
    return cases


def linear_solve_worst(n: int, rng: random.Random) -> list[tuple]:
    # Cramer's rule takes d + 1 Leibniz sums of d! terms: the dimension grows with log n
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    d = max(n.bit_length() - LSOLVE_DIM_SHIFT, 1)
    return [(random_matrix(d, rng), [rng.randint(-9, 9) for _ in range(d)])]


def oracle_tridiagonal_solve(a, b, c, d):
    # x of the tridiagonal system (row i: a[i] x[i-1] + b[i] x[i] + c[i] x[i+1] = d[i];
    # a[0] and c[-1] unused) as dense Gaussian elimination without pivoting
    # computes it in floats: the float result depends on the operation order,
    # so the order is part of the definition:
    # ([0, 1], [2, 2], [1, 0], [3, 3]) gives [1.0, 1.0]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(d)
    m: list[list[float]] = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] = b[i]
        if i > 0:
            m[i][i - 1] = a[i]
        if i < n - 1:
            m[i][i + 1] = c[i]
    r = list(d)
    for i in range(n):
        for k in range(i + 1, n):
            f = m[k][i] / m[i][i]
            for j in range(i, n):
                m[k][j] -= f * m[i][j]
            r[k] -= f * r[i]
    x: list[float] = [0] * n
    for i in reversed(range(n)):
        s = r[i]
        for j in range(i + 1, n):
            s -= m[i][j] * x[j]
        x[i] = s / m[i][i]
    return x


def tridiagonal_solve_exhaustive():
    # diagonally dominant systems up to 2 x 2: no zero pivot, the oracle never raises
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [([], [], [], [])]
    cases += [([0], [b], [0], [d]) for b in (2, 3, -3) for d in (-1, 0, 1, 2)]
    for a1, c0 in itertools.product((-1, 0, 1), repeat=2):
        for b, d in itertools.product(itertools.product((2, 3), repeat=2), repeat=2):
            cases.append(([0, a1], list(b), [c0, 0], list(d)))
    return cases


def tridiagonal_solve_cases(rng: random.Random) -> list[tuple]:
    # diagonally dominant float systems up to 6 x 6 (|a| + |c| <= 2 < |b|): values
    # such as 0.1 are inexact in binary, so a reordered rewrite rounds differently
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    side = (-1, 0, 1, 0.1, 0.3, -0.7)
    cases = []
    for _ in range(150):
        n = rng.randint(0, 6)
        a, c = ([rng.choice(side) for _ in range(n)] for _ in range(2))
        b = [rng.choice((3, 4, 5.5, -3.3)) for _ in range(n)]
        cases.append((a, b, c, [rng.choice((*side, 2.5, 1000)) for _ in range(n)]))
    return cases


def tridiagonal_solve_worst(n: int, rng: random.Random) -> list[tuple]:
    # n cells of the dense matrix: bands of length sqrt(n), diagonally dominant
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    m = math.isqrt(n)
    a, c, d = ([rng.uniform(-1, 1) for _ in range(m)] for _ in range(3))
    return [(a, [rng.uniform(3, 4) for _ in range(m)], c, d)]


def oracle_nth_permutation(items, n):
    # the n-th (0-based) ordering of the positions of items in lexicographic
    # order, as itertools.permutations yields them; None outside [0, k!).
    # ([0, 1, 2], 3) gives (1, 2, 0)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    orders = sorted(itertools.permutations(range(len(items))))
    if not 0 <= n < len(orders):
        return None
    return tuple(items[i] for i in orders[n])


def nth_permutation_cases(rng: random.Random) -> list[tuple]:
    # up to 6 items with duplicates, indices just past both ends included
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        items = [rng.randint(-2, 3) for _ in range(rng.randint(0, 6))]
        cases.append((items, rng.randint(-2, math.factorial(len(items)) + 1)))
    return cases


def nth_permutation_worst(n: int, rng: random.Random) -> list[tuple]:
    # index n over the fewest items with k! > n: the scan walks n permutations
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    k = 1
    while math.factorial(k) <= n:
        k += 1
    return [(list(range(k)), n), ([rng.randint(0, 3) for _ in range(k)], n)]


def oracle_count_larger_perms(n):
    # how many distinct integers, rearranging the digits of n >= 0, exceed n;
    # (112,) gives 2 (121, 211)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return len({v for v in (int("".join(p)) for p in itertools.permutations(str(n))) if v > n})


def count_larger_perms_worst(n: int, rng: random.Random) -> list[tuple]:
    # k = min(8, 4 + n // 50) digits ascending, so every arrangement but n is
    # larger; repeated digits too. 4 digits at least: the replacement's
    # cutoff; the cap keeps k! inside the line budget
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    k = min(8, 4 + n // 50)
    return [(int("12345678"[:k]),), (int("11223344"[:k]),)]


def oracle_restricted_strings_count(days):
    # attendance records of length days over O (on time), A (absent), L
    # (late) with at most one L and never three A in a row, grown one day
    # at a time from the definition; (4,) gives 43 (Euler 191)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    def grow(left, lates, run):
        # quadfix false positive: an oracle is the brute-force reference definition
        # by design: it is the slow side everything else is checked against.
        if lates > 1 or run > 2:
            return 0
        if left == 0:
            return 1
        return (
            grow(left - 1, lates, 0) + grow(left - 1, lates, run + 1) + grow(left - 1, lates + 1, 0)
        )

    return grow(days, 0, 0)


def oracle_subset_sum_counts(items):
    # out[s] = how many index subsets of items (ints >= 0) sum to s, for s in
    # 0..sum(items); ([1, 1],) gives [1, 2, 1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = [0] * (sum(items) + 1)
    for k in range(len(items) + 1):
        for idx in itertools.combinations(range(len(items)), k):
            out[sum(items[i] for i in idx)] += 1
    return out


def oracle_prime_partition_count(n):
    # how many multisets of primes sum to n (0 for n < 0, 1 for n == 0):
    # choose the largest part p, then partition the rest into primes <= p;
    # (10,) gives 5 (Euler 77)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    primes = [p for p in range(2, n + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]

    @functools.cache
    def parts(rest, largest):
        if rest == 0:
            return 1
        return sum(parts(rest - p, p) for p in primes if p <= min(rest, largest))

    return parts(n, n) if n >= 0 else 0


LEHMER_FROM = 8  # items from which oracle_permutation_rank counts instead of listing n!


def oracle_permutation_rank(perm):
    # the 0-based position of perm among every ordering of its (distinct)
    # items in lexicographic order; ([1, 2, 0],) gives 3. From LEHMER_FROM items the
    # n! orderings are not listed: lehmer_rank counts the same position
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if len(perm) >= LEHMER_FROM:
        return lehmer_rank(perm)
    return sorted(itertools.permutations(perm)).index(tuple(perm))


def lehmer_rank(perm):
    # orderings before perm, counted per position: (later items below perm[i]) * (n - 1 - i)!,
    # the factorial number system; ([1, 2, 0],) gives 1 * 2! + 1 * 1! + 0 = 3
    # quadfix false positive: an oracle helper: the brute-force count of smaller later items.
    n = len(perm)
    return sum(
        sum(perm[j] < perm[i] for j in range(i + 1, n)) * math.factorial(n - 1 - i)
        for i in range(n)
    )


def distinct_orderings(alphabet: tuple, hi: int):
    # every ordering of every subset of up to hi distinct items of alphabet
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for k in range(hi + 1):
        for combo in itertools.combinations(alphabet, k):
            for perm in itertools.permutations(combo):
                yield (list(perm),)


def shuffled(n: int, rng: random.Random) -> list[int]:
    # a seeded shuffle of 0..n-1
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    perm = list(range(n))
    rng.shuffle(perm)
    return perm


def oracle_inverse_permutation(perm):
    # q with q[perm[i]] == i, for perm a permutation of 0..n-1: q[v] is the
    # position holding v; ([1, 2, 0],) gives [2, 0, 1]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(perm)
    return [next(i for i in range(n) if perm[i] == v) for v in range(n)]


def oracle_is_permutation(a, b):
    # is b a rearrangement of a: every item of a matched to its own item of
    # b (container equality: `is` or ==), nothing of b left over;
    # ([0, 0], [0, 1]) gives False
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    used = [False] * len(b)
    for x in a:
        j = next((j for j, y in enumerate(b) if not used[j] and (y is x or y == x)), None)
        if j is None:
            return False
        used[j] = True
    return all(used)


def is_permutation_cases(rng: random.Random) -> list[tuple]:
    # half shuffles (True), half near misses: one item changed or dropped
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, True, "a", -1)
    cases = []
    for t in range(200):
        a = [rng.choice(pool) for _ in range(rng.randint(0, 8))]
        b = list(a)
        rng.shuffle(b)
        if t % 4 == 1 and b:
            b[rng.randrange(len(b))] = rng.choice(pool)  # one item changed
        elif t % 4 == 3 and b:
            b.pop()  # one item dropped
        cases.append((a, b))

    # past isperm_counter's 32-item gate: a shuffle, then the same pair with one item changed
    a = [rng.choice(pool) for _ in range(rng.randint(32, 40))]
    b = list(a)
    rng.shuffle(b)
    cases.append((a, b))
    cases.append((a, b[:-1] + ["b"]))
    return cases


def oracle_permutation_parity(perm):
    # the sign of a permutation of 0..n-1: the sign of the product of
    # (perm[j] - perm[i]) over i < j, 1 even, -1 odd; ([1, 2, 0],) gives 1
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    negative = sum(
        1 for i, j in itertools.combinations(range(len(perm)), 2) if perm[j] - perm[i] < 0
    )
    return -1 if negative % 2 else 1


def oracle_triangle_max_path(rows):
    # the largest top-to-bottom path sum of a triangle (row i has i + 1 entries),
    # each step to column j or j + 1 of the next row; 0 when empty. Right fold, so
    # floats keep the recursive form's rounding: ([[1], [2, 3]],) gives 4
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if not rows:
        return 0
    best = None
    for steps in itertools.product((0, 1), repeat=len(rows) - 1):
        cols = list(itertools.accumulate(steps, initial=0))
        total = 0
        for i in range(len(rows) - 1, -1, -1):
            total = rows[i][cols[i]] + total
        if best is None or total > best:
            best = total
    return best


TRIANGLE_MAX_ROWS = 14  # worst-model cap: the recursion pays 2^rows calls


def triangle_cases():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    # every triangle up to 3 rows over three values, and 4 rows over two
    for n_rows, alphabet in (
        (0, (0,)),
        (1, (-1, 0, 2)),
        (2, (-1, 0, 2)),
        (3, (-1, 0, 2)),
        (4, (-1, 1)),
    ):
        cells = n_rows * (n_rows + 1) // 2
        for flat in itertools.product(alphabet, repeat=cells):
            yield ([list(flat[i * (i + 1) // 2 : (i + 1) * (i + 2) // 2]) for i in range(n_rows)],)


def triangle_worst(n, rng):
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    # rows grow slowly with n (6 at n = 50, 12 at 200): the recursion doubles
    # per row, the fold reads each of the rows * (rows + 1) / 2 cells once
    n_rows = min(TRIANGLE_MAX_ROWS, 4 + n // 25)
    return [([[rng.randint(-9, 9) for _ in range(i + 1)] for i in range(n_rows)],)]


def oracle_collatz_longest(ub):
    # the start 1 <= s < ub whose Collatz chain (s down to 1, both counted) has
    # the most terms, the smallest such s on a tie; 0 when ub <= 1. (10,) gives
    # 9: 20 terms; (20,) gives 18, tied with 19 at 21 terms
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best, best_terms = 0, 0
    for s in range(1, ub):
        x, terms = s, 1
        while x != 1:
            x = x // 2 if x % 2 == 0 else 3 * x + 1
            terms += 1
        if terms > best_terms:
            best, best_terms = s, terms
    return best


def oracle_square_digit_chain_count(limit):
    # how many starts 1 <= n < limit reach 89 by repeatedly summing the squares
    # of their digits (every chain ends at 1 or in 89's cycle); (10,) gives 7:
    # all of 2..9 but 7, which reaches 1
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    count = 0
    for n in range(1, limit):
        x = n
        while x not in (1, 89):
            x = sum(int(c) ** 2 for c in str(x))
        count += x == 89
    return count


def oracle_van_eck(n):
    # the first n terms of Van Eck's sequence (A181391): the first is 0, then
    # each term is how far back the previous term last occurred, or 0 when it
    # is new; [] for n <= 0. (10,) gives [0, 0, 1, 0, 2, 0, 2, 2, 1, 6]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    seq: list[int] = []
    while len(seq) < n:
        if not seq:
            seq.append(0)
            continue
        x = seq[-1]
        j = len(seq) - 2
        while j >= 0 and seq[j] != x:
            j -= 1
        seq.append(len(seq) - 1 - j if j >= 0 else 0)
    return seq


def oracle_self_numbers(n):
    # the self numbers (A003052) in 1..n: k is generated when j + digit sum(j)
    # == k for some j >= 1, so the self ones have no such j; [] for n <= 0.
    # (20,) gives [1, 3, 5, 7, 9, 20]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for k in range(1, n + 1):
        generated = False
        for j in range(1, k):
            x, total = j, 0
            while x:
                total += x % 10
                x //= 10
            if j + total == k:
                generated = True
                break
        if not generated:
            out.append(k)
    return out


def oracle_min_swaps(p):
    # fewest swaps of two items sorting a permutation of 0..n-1: a cycle of
    # length L takes L - 1 swaps, so n - cycles. [2, 1, 0] gives 1 (swap 0, 2)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    seen = [False] * len(p)
    cycles = 0
    for i in range(len(p)):
        if not seen[i]:
            cycles += 1
            j = i
            while not seen[j]:
                seen[j] = True
                j = p[j]
    return len(p) - cycles


def oracle_pairwise_xor_sum(a):
    # sum of a[i] ^ a[j] over i < j; XOR on ints (1 ^ True = 0), other items
    # raise as ^ does. [1, 2, 3] gives 3 + 2 + 1 = 6
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(a[i] ^ a[j] for i in range(len(a)) for j in range(i + 1, len(a)))


def oracle_modular_inverse(a, m):
    # smallest x in 0..m-1 with (a * x - 1) % m == 0, or None; m <= 0 has an
    # empty range, so None. (3, 10) gives 7; (2, 4) gives None (gcd 2)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for x in range(m):
        if (a * x - 1) % m == 0:
            return x
    return None


def oracle_digit_count_upto(n, d):
    # how many times the digit d (0..9) is written in 1, 2, ..., n, no leading
    # zeros; 0 when n < 1. Euler 156's f(n, d): (13, 1) gives 6 (1, 10, 11
    # twice, 12, 13)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(str(k).count(str(d)) for k in range(1, n + 1))


def oracle_next_poly_terms(ys):
    # out[k - 1] = P_k(k + 1), P_k the polynomial of degree < k through
    # (1, ys[0]), ..., (k, ys[k - 1]), each fitted by Lagrange in exact
    # Fractions: Euler 101's OP(k, k + 1); ([1, 8, 27, 64],) gives [1, 15, 58, 125]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for k in range(1, len(ys) + 1):
        v = Fraction(0)
        for i in range(1, k + 1):
            term = Fraction(ys[i - 1])
            for j in range(1, k + 1):
                if j != i:
                    term *= Fraction(k + 1 - j, i - j)
            v += term
        out.append(int(v))
    return out


NEXT_POLY_MAX_LEN = 60  # worst-model cap: the fits cost k^2 per prefix, n^3 / 3 lines


def next_poly_cases():
    # every list up to length 4 over four values, then values past a float's 53 bits
    yield from ((ys,) for ys in lists((-2, 0, 1, 5), 0, 4))
    yield from (([0, 2**53 + 1],), ([2**60, -(2**60), 3],), ([10**18] * 5,))


def oracle_cube_roots_of_unity_count(n):
    # how many residues x mod n have x^3 == 1 (mod n); 0 for n < 1. (91,) gives
    # 9: Euler 272's C(91) = 8 counts 1 < x < 91, x = 1 is the ninth
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum((x**3 - 1) % n == 0 for x in range(n))


def oracle_farey_count_between(limit):
    # Euler 73: how many reduced fractions a/b lie strictly between 1/3 and 1/2
    # with b <= limit; (8,) gives 3: 3/8, 2/5, 3/7
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(
        math.gcd(a, b) == 1
        for b in range(1, limit + 1)
        for a in range(1, b)
        if b < 3 * a and 2 * a < b
    )


def oracle_chinese_remainder(rs, ms):
    # smallest x >= 0 with x = r_i (mod m_i) for every i, None if there is none;
    # the congruence reads (x - r) % m == 0, so a residue outside 0..m-1 is the
    # same congruence; ([1, 2], [3, 5]) gives 7, ([0, 1], [2, 4]) gives None
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    total = 1
    for m in ms:
        total *= m
    for x in range(total + 1):
        if all((x - r) % m == 0 for r, m in zip(rs, ms, strict=False)):
            return x
    return None


def chinese_remainder_cases(rng: random.Random) -> list[tuple]:
    # coprime and non-coprime moduli, residues left unreduced, unsolvable systems
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(90):
        k = rng.randint(1, 4)
        ms: list[int] = []
        while len(ms) < k:
            m = rng.randint(1, 12)
            if math.prod(ms + [m]) <= 300:
                ms.append(m)
        cases.append(([rng.randint(0, m + 2) for m in ms], ms))
    return cases


def oracle_sqrt_cf_period(n):
    # the period of the continued fraction of sqrt(n): the expansion of a
    # quadratic irrational is purely periodic, so the period is the number of
    # steps until the exact (m, d, a) state returns to its first value; a
    # perfect square terminates at once (period 0); (23,) gives 4
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    a0 = math.isqrt(n)
    if a0 * a0 == n:
        return 0
    m, d, a = 0, 1, a0
    first = None
    steps = 0
    while True:
        m = d * a - m
        d = (n - m * m) // d
        a = (a0 + m) // d
        steps += 1
        if first is None:
            first = (m, d, a)
        elif (m, d, a) == first:
            return steps - 1


def sqrt_cf_cases(rng: random.Random) -> list[tuple]:
    # squares, long periods, the two blocks the decoys need
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [(rng.randint(0, 2200),) for _ in range(70)] + [
        (139,),  # the float64 decoy's first miss: period 18 read as 393
        (819,),  # the half-window decoy's nine 1s: period 10 read as 1
    ]


def sqrt_cf_worst(n):
    """n at size n: the non-square in [n/2, n] with the longest period, so the
    float expansion runs to the period and the block search scans it."""
    # quadfix false positive: a spec input generator or oracle helper: it picks
    # the worst-case input the spec's own cases need, never runs on the
    # analysed program.
    best, best_p = 2, 0
    for k in range(max(2, n - n // 2), n + 1):
        r = math.isqrt(k)
        if r * r == k:
            continue
        m, d, a, p = 0, 1, r, 0
        while a != 2 * r:
            m = d * a - m
            d = (k - m * m) // d
            a = (r + m) // d
            p += 1
        if p > best_p:
            best, best_p = k, p
    return best


def oracle_pell_min_x(d):
    # the smallest x > 1 with x^2 - D y^2 = 1 for an integer y >= 1, from the
    # definition: y = 1, 2, ... until 1 + D y^2 is a perfect square; (2,) gives
    # 3, (7,) gives 8; a square D has no solution with y >= 1, so the scan
    # would never end: the case sets keep squares out. Past y = 10**5 the scan
    # is out of brute reach (the case sets never need more than y = 9100 at
    # D = 53; the next record, D = 61, sits at y ~ 2.3e8): it raises, which
    # run_safe reports as behaviour, so a probe by another spec's cases (the
    # pairwise spec test, sqrt_cf_period's non-squares) mismatches at once
    # instead of grinding for hours.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    for y in range(1, 100_000):
        t = d * y * y + 1
        x = math.isqrt(t)
        if x * x == t:
            return x
    raise ValueError("pell scan past y = 10**5: out of brute reach")


def pell_cases(rng: random.Random) -> list[tuple]:
    # non-squares only: a square D has no solution with y >= 1; the scan
    # reaches every D below 61 (the largest y is 9100 at D = 53), plus the
    # D = n^2 + 1 family (x, y) = (2n^2 + 1, 2n), whose scan stays short
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [(d,) for d in (rng.randint(2, 60) for _ in range(25)) if math.isqrt(d) ** 2 != d]
    return cases + [(n * n + 1,) for n in range(1, 51)]


def oracle_tetration_mod(a, k, m):
    # a tetrated k times (a tower of k a's, 0 tetrated 0 times is 1), mod m;
    # the tower computed exactly, then reduced: only small (a, k) pairs stay
    # reachable (2 tetrated 5 times has 19729 digits, 6 is out of reach);
    # (2, 3, 3) gives 1: 2^2^2 = 16, 16 mod 3
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if k == 0:
        return 1 % m
    t = a
    for _ in range(k - 1):
        t = a**t
    return t % m


def tetration_cases(rng: random.Random) -> list[tuple]:
    # every reachable (a, k): the tower of a below 6 stays computable to
    # height 3 (5 tetrated 3 times is 5^3125), of 2 to height 5
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return (
        [
            (a, k, rng.randint(1, 10**6))
            for a in (0, 1)
            for k in rng.sample(range(0, 9), 3)
            for _ in range(1)
        ]
        + [
            (a, k, rng.randint(1, 10**6))
            for a in range(2, 6)
            for k in range(0, 4)
            for _ in range(3)
        ]
        + [(2, k, rng.randint(1, 10**6)) for k in (4, 5) for _ in range(6)]
        + [(3, 3, rng.randint(1, 10**6)) for _ in range(6)]
        + [(4, 3, rng.randint(1, 10**6)) for _ in range(3)]
        + [(5, 3, rng.randint(1, 10**6)) for _ in range(3)]
    )


def oracle_digit_sum_constrained_count(digits, bound):
    # how many numbers with `digits` digits (no leading zero) have every 3
    # consecutive digits summing <= bound, from the definition: every number
    # in 10^(digits-1)..10^digits - 1, every window checked; (3, 1) gives 4:
    # 100, 101, 110, 200; Euler 164's (20, 9) gives 378158756814587
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if digits <= 0:
        return 0
    count = 0
    for n in range(10 ** (digits - 1), 10**digits):
        ds = str(n)
        if all(sum(map(int, ds[i : i + 3])) <= bound for i in range(len(ds) - 2)):
            count += 1
    return count


def digit_sum_cases(rng: random.Random) -> list[tuple]:
    # the enumeration stays inside identify's line budget: 3 digits cost 900
    # numbers a case, 4 digits only twice
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [(rng.randint(1, 3), rng.randint(-2, 27)) for _ in range(40)] + [
        (4, rng.randint(0, 9)) for _ in range(2)
    ]


def oracle_closest_pair_points(points):
    # the smallest squared distance between two points, inf without a pair;
    # ([[0, 0], [1, 1]],) gives 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = math.inf
    for i in range(len(points)):
        for j in range(i + 1, len(points)):
            dx = points[i][0] - points[j][0]
            dy = points[i][1] - points[j][1]
            best = min(best, dx * dx + dy * dy)
    return best


def closest_pair_points_cases(rng: random.Random) -> list[tuple]:
    # points of a 6x6 grid, duplicates included
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [
        ([[rng.randint(0, 5), rng.randint(0, 5)] for _ in range(rng.randint(0, 12))],)
        for _ in range(150)
    ]


def oracle_is_bipartite(adj):
    # True if the undirected graph (every edge listed in both rows) has a
    # 2-colouring, from the definition: every colouring of the n vertices
    # tried; a self-loop makes both colours of its vertex conflict
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    for mask in range(1 << n):
        if all((mask >> u & 1) != (mask >> v & 1) for u in range(n) for v in adj[u]):
            return True
    return False


def bipartite_exhaustive():
    # every undirected graph (self-loops included) on n <= 3 nodes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(4):
        pairs = [(u, v) for u in range(n) for v in range(u, n)]
        for edges in itertools.product((0, 1), repeat=len(pairs)):
            adj: list[list[int]] = [[] for _ in range(n)]
            for (u, v), has in zip(pairs, edges, strict=True):
                if has:
                    adj[u].append(v)
                    if v != u:
                        adj[v].append(u)
            yield (adj,)


def bipartite_cases(rng: random.Random) -> list[tuple]:
    # symmetric graphs up to 7 nodes: the 2^n colouring scan stays inside
    # identify's line budget
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(100):
        n = rng.randint(0, 7)
        adj: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u, n):
                if rng.random() < (0.35 if u == v else 0.3):
                    adj[u].append(v)
                    if v != u:
                        adj[v].append(u)
        cases.append((adj,))
    # the greedy colouring decoy's crown (K3,3 minus a matching), vertex order
    # a0, b0, b1, b2, a1, a2: first-fit needs a third colour
    cases.append(([[2, 3], [4, 5], [0, 5], [0, 4], [1, 2], [1, 2, 3]],))
    # the first-component decoy: a triangle in the second component
    cases.append(([[1], [0], [3, 4], [2, 4], [2, 3]],))
    return cases


def oracle_longest_dag_path(adj):
    # the number of edges on the longest directed path, from the definition:
    # every permutation of the nodes tried as a path order; the cases keep
    # the graph acyclic, so simple paths suffice; ([[1, 2], [2], []],) gives 2
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    best = 0
    for perm in itertools.permutations(range(n)):
        run = 0
        for i in range(len(perm) - 1):
            if perm[i + 1] in adj[perm[i]]:
                run += 1
            else:
                break
        best = max(best, run)
    return best


def dag_cases(rng: random.Random) -> list[tuple]:
    # random DAGs: edges only from i to j for i < j
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(120):
        n = rng.randint(0, 6)
        adj: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.35:
                    adj[u].append(v)
        cases.append((adj,))
    # the BFS-levels decoy's case: 0 -> 1 -> 2 and 0 -> 2
    cases.append(([[1, 2], [2], []],))
    return cases


def oracle_stable_matching(donors, recips):
    # the donor-optimal stable matching: among the perfect matchings with no
    # blocking pair (donor d prefers r over its match while r prefers d over
    # hers), the lexicographically best by each donor's preference rank in
    # turn; Gale-Shapley with the donors proposing computes exactly it
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(donors)
    if n == 0:
        return []
    best = None
    for perm in itertools.permutations(range(n)):
        stable = True
        for d in range(n):
            for r in donors[d]:
                if r == perm[d]:
                    break
                cur = perm.index(r)
                if donors[d].index(r) < donors[d].index(perm[d]) and recips[r].index(d) < recips[
                    r
                ].index(cur):
                    stable = False
        if not stable:
            continue
        key = [donors[d].index(perm[d]) for d in range(n)]
        if best is None or key < best[0]:
            best = (key, list(perm))
    return best[1] if best else None


def stable_matching_exhaustive():
    # every pair of preference profiles on n <= 2 (each row a permutation)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(3):
        rows = [list(p) for k in range(n + 1) for p in itertools.permutations(range(n))]
        for d_rows in itertools.product(rows, repeat=n):
            for r_rows in itertools.product(rows, repeat=n):
                yield ([list(r) for r in d_rows], [list(r) for r in r_rows])


def stable_matching_cases(rng: random.Random) -> list[tuple]:
    # square profiles: every row a permutation of 0..n-1
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(60):
        n = rng.randint(0, 5)
        donors = [rng.sample(range(n), n) for _ in range(n)]
        recips = [rng.sample(range(n), n) for _ in range(n)]
        cases.append((donors, recips))
    # the first-fit decoy's case: the donors both want recipient 0, who
    # prefers donor 1
    cases.append(([[0, 1], [0, 1]], [[1, 0], [0, 1]]))
    return cases


BAND_PATH_ROWS = (16, 20)  # banded_solve cases this large reach the band path of band_elimination
BAND_WORST_WIDTH = 2  # banded_solve worst model: bands on each side of the diagonal


def oracle_banded_solve(a, d):
    # x of A x = d as dense Gaussian elimination without pivoting computes it in
    # floats: the float result depends on the operation order, so the order is
    # part of the definition; a banded A leaves most steps eliminating zeros:
    # ([[2, 1], [1, 2]], [3, 3]) gives [1.0, 1.0]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    m = [list(row) for row in a]
    r = list(d)
    for i in range(n):
        for k in range(i + 1, n):
            f = m[k][i] / m[i][i]
            for j in range(i, n):
                m[k][j] -= f * m[i][j]
            r[k] -= f * r[i]
    x: list[float] = [0] * n
    for i in reversed(range(n)):
        s = r[i]
        for j in range(i + 1, n):
            s -= m[i][j] * x[j]
        x[i] = s / m[i][i]
    return x


def band_matrix(n, lo, hi, side, diag, rng):
    """An n x n matrix with lo bands below and hi above the diagonal."""
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    a = [[rng.choice(side) if -lo <= j - i <= hi else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        a[i][i] = rng.choice(diag)
    return a


def banded_solve_exhaustive():
    # every system up to 2 x 2 the oracle solves (no zero pivot)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = [([], [])]
    cases += [([[a]], [b]) for a in (-1, 2, 3) for b in (-1, 0, 2)]
    rhs = list(itertools.product((-1, 0, 2), repeat=2))
    for a in square_matrices((-1, 0, 1, 2), 2):
        if a[0][0] and a[1][1] - a[1][0] / a[0][0] * a[0][1]:
            cases += [(a, list(b)) for b in rhs]
    return cases


def banded_solve_cases(rng: random.Random) -> list[tuple]:
    # diagonally dominant float band systems (off-diagonal cells within 1, at most
    # 6 a row, below |diagonal| >= 7) up to 6 x 6, and some from the band path's
    # cutoff: values such as 0.1 are inexact in binary, so a reordered rewrite
    # rounds differently
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    side = (-1, 0, 1, 0.1, 0.3, -0.7)
    diag = (7, 8, 9.5, -7.3)
    cases = []
    for k in range(150):
        n = rng.randint(*BAND_PATH_ROWS) if k % 5 == 0 else rng.randint(0, 6)
        lo, hi = rng.randint(0, 3), rng.randint(0, 3)
        a = band_matrix(n, lo, hi, side, diag, rng)
        cases.append((a, [rng.choice((*side, 2.5, 1000)) for _ in range(n)]))
    return cases


def banded_solve_worst(n: int, rng: random.Random) -> list[tuple]:
    # n cells of the dense matrix: dimension sqrt(n), a few bands, diagonally dominant
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    m = math.isqrt(n)
    w = BAND_WORST_WIDTH
    a = [[rng.uniform(-1, 1) if abs(j - i) <= w else 0 for j in range(m)] for i in range(m)]
    for i in range(m):
        a[i][i] = rng.uniform(2 * w + 1, 2 * w + 2)
    return [(a, [rng.uniform(-1, 1) for _ in range(m)])]


def oracle_continued_fraction(x, y):
    # Euclidean partial quotients of x / y (y != 0), floor division so
    # negative values work too; the zero remainder ends it:
    # 415/93 gives [4, 2, 6, 7], 21/13 gives [1, 1, 1, 1, 1, 2]
    out = []
    while y:
        q, r = divmod(x, y)
        out.append(q)
        x, y = y, r
    return out


def continued_fraction_cases(rng: random.Random) -> list[tuple]:
    cases = []
    for _ in range(300):
        x = rng.randint(-200, 200)
        y = rng.randint(-200, 200) or 1  # 0 has no continued fraction
        cases.append((x, y))
    # consecutive Fibonacci numbers: the longest expansion for their size
    a, b = 1, 1
    for _ in range(12):
        a, b = b, a + b
        cases.append((b, a))
    return cases


def continued_fraction_worst(n: int, rng: random.Random) -> list[tuple]:
    # consecutive Fibonacci numbers: every quotient but the last is 1, the
    # slowest case of Euclid, so the expansion has ~n quotients
    a, b = 1, 1
    for _ in range(n):
        a, b = b, a + b
    return [(b, a)]


def _reachable(adj, src, dst, skip_edge=None):
    # BFS from src to dst, ignoring one undirected edge (a (u, v) pair)
    # quadfix false positive: every node is pushed once and its row read once: one
    # pass over the nodes and edges.
    seen = {src}
    stack = [src]
    while stack:
        u = stack.pop()
        if u == dst:
            return True
        for v in adj[u]:
            if skip_edge is not None and {u, v} == set(skip_edge):
                continue
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return False


def _component_count(adj, skip_vertex=None):
    # number of connected components, one vertex (and its edges) left out
    # quadfix false positive: every node is pushed once and its row read once: one
    # pass over the nodes and edges.
    n = len(adj)
    seen = {skip_vertex} if skip_vertex is not None else set()
    count = 0
    for start in range(n):
        if start in seen:
            continue
        count += 1
        seen.add(start)
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
    return count


def _path_graph(n):
    # the undirected path 0 - 1 - ... - (n - 1), every edge listed in both rows
    adj: list[list[int]] = [[] for _ in range(n)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    return adj


def max_flow_worst(n: int, rng: random.Random) -> list[tuple]:
    # k disjoint two-step paths from s to t: the unit-augmenting DFS pays one
    # path per scan, Dinic clears them all in one phase
    k = max(1, n // 2)
    adj: list[list[list[int]]] = [[] for _ in range(2 * k + 2)]
    for i in range(k):
        a, b = 2 + 2 * i, 3 + 2 * i
        adj[0].append([a, 1])
        adj[a].append([b, 1])
        adj[b].append([1, 1])
    return [(adj, 0, 1)]


def _undirected_edges(adj):
    # every edge once, as an ascending pair (the rows list each edge twice)
    # quadfix false positive: the inner loop reads u's own row: one pass over the edges.
    return sorted({(min(u, v), max(u, v)) for u in range(len(adj)) for v in adj[u]})


def oracle_strongly_connected_components(adj):
    # the component of u is {v : v reaches u and u reaches v}, labelled by
    # its smallest node, from the definition: [[1], [0], []] gives [0, 0, 2]
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    reverse: list[list[int]] = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            reverse[v].append(u)
    out = []
    for u in range(n):
        forward = {u}
        stack = [u]
        while stack:
            x = stack.pop()
            for v in adj[x]:
                if v not in forward:
                    forward.add(v)
                    stack.append(v)
        backward = {u}
        stack = [u]
        while stack:
            x = stack.pop()
            for v in reverse[x]:
                if v not in backward:
                    backward.add(v)
                    stack.append(v)
        out.append(min(forward & backward))
    return out


def scc_exhaustive():
    # every directed graph (self-loops included) on n <= 3 nodes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(4):
        pairs = [(u, v) for u in range(n) for v in range(n)]
        for bits in itertools.product((0, 1), repeat=len(pairs)):
            adj: list[list[int]] = [[] for _ in range(n)]
            for (u, v), on in zip(pairs, bits, strict=True):
                if on:
                    adj[u].append(v)
            yield (adj,)


def scc_cases(rng: random.Random) -> list[tuple]:
    # sparse and dense digraphs up to 8 nodes, cycles and chains among them
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(120):
        n = rng.randint(0, 8)
        adj: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if rng.random() < 0.25:
                    adj[u].append(v)
        cases.append((adj,))
    cases.append(([[1], [2], [0]],))  # one 3-cycle
    cases.append(([[1], [2], []],))  # a chain
    return cases


def eulerian_worst(n: int, rng: random.Random) -> list[tuple]:
    # K_k with two pendant edges (k = min(5, 2 + n // 60)): four odd vertices,
    # so no trail exists and the backtracking search must explore every
    # partial trail, while the parity-and-connectivity check is one pass
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    k = min(5, 2 + n // 60)
    adj = [[v for v in range(k) if v != u] for u in range(k)]
    for at in (0, 1):
        adj[at].append(len(adj))
        adj.append([at])
    return [(adj,)]


def oracle_bridges(adj):
    # an edge is a bridge when its endpoints are disconnected without it,
    # from the definition; self-loops never are: [[1], [0, 2], [1]] gives
    # [[1, 2]] (the 0-1 edge lies on a cycle? no: 0-1 and 1-2 are both bridges
    # in a path, the triangle [[1, 2], [0, 2], [0, 1]] has none)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    out = []
    for u, v in _undirected_edges(adj):
        if u == v:
            continue
        if not _reachable(adj, u, v, skip_edge=(u, v)):
            out.append([u, v])
    return out


def undirected_exhaustive():
    # every undirected graph (self-loops included) on n <= 4 nodes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(5):
        pairs = [(u, v) for u in range(n) for v in range(u, n)]
        for bits in itertools.product((0, 1), repeat=len(pairs)):
            adj: list[list[int]] = [[] for _ in range(n)]
            for (u, v), on in zip(pairs, bits, strict=True):
                if on:
                    adj[u].append(v)
                    if u != v:
                        adj[v].append(u)
            yield (adj,)


def undirected_cases(rng: random.Random) -> list[tuple]:
    # sparse and dense undirected graphs up to 8 nodes
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(120):
        n = rng.randint(0, 8)
        adj: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u, n):
                if rng.random() < (0.3 if u == v else 0.25):
                    adj[u].append(v)
                    if u != v:
                        adj[v].append(u)
        cases.append((adj,))
    cases.append(([[1], [0, 2], [1, 3], [2]],))  # a path: every edge a bridge
    cases.append(([[1, 2], [0, 2], [0, 1]],))  # a triangle: none
    return cases


def eulerian_cases(rng: random.Random) -> list[tuple]:
    # sparse undirected graphs up to 6 nodes: the backtracking search stays
    # inside identify's line budget on them (dense ones explode)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(80):
        n = rng.randint(0, 6)
        adj: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u, n):
                if rng.random() < 0.2:
                    adj[u].append(v)
                    if u != v:
                        adj[v].append(u)
        cases.append((adj,))
    cases.append(([[1, 2], [0, 2], [0, 1]],))  # a triangle: a circuit
    return cases


def oracle_articulation_points(adj):
    # v is a cut vertex when removing it leaves more components than before
    # (an isolated v lowers the count, so it is not one), from the definition:
    # the centre of a star is, the nodes of a triangle are not
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    base = _component_count(adj)
    return [v for v in range(len(adj)) if _component_count(adj, skip_vertex=v) > base]


def oracle_eulerian_trail(adj):
    # True when one trail uses every edge exactly once, from the definition:
    # every start and every edge order tried; self-loops are edges too
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    edges = _undirected_edges(adj)

    def search(at, left):
        # quadfix false positive: part of the oracle: brute force by design.
        if not left:
            return True
        for i, (u, v) in enumerate(left):
            if at in (u, v):
                rest = left[:i] + left[i + 1 :]
                if search(v if at == u else u, rest):
                    return True
        return False

    starts = {x for edge in edges for x in edge} or {0}
    return any(search(s, edges) for s in starts)


def oracle_minimum_spanning_tree(n, edges):
    # the lightest spanning tree, every set of n - 1 edges tried, from the
    # definition; n <= 1 is 0 and a disconnected graph None
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    if n <= 1:
        return 0
    best = None
    for combo in itertools.combinations(range(len(edges)), n - 1):
        seen = {0}
        changed = True
        while changed:
            changed = False
            for i in combo:
                u, v, _w = edges[i]
                if (u in seen) != (v in seen):
                    seen.update((u, v))
                    changed = True
        if len(seen) == n:
            total = sum(edges[i][2] for i in combo)
            if best is None or total < best:
                best = total
    return best


def mst_exhaustive():
    # every graph on n <= 3 nodes with weights 0..2, every edge once
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(4):
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        for bits in itertools.product((0, 1), repeat=len(pairs)):
            live = [p for p, on in zip(pairs, bits, strict=True) if on]
            for weights in itertools.product((0, 1, 2), repeat=len(live)):
                yield (n, [[u, v, w] for (u, v), w in zip(live, weights, strict=True)])


def mst_cases(rng: random.Random) -> list[tuple]:
    # up to 7 nodes and 10 edges, negative weights included
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(120):
        n = rng.randint(0, 7)
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(pairs)
        edges = [[u, v, rng.randint(-3, 5)] for u, v in pairs[: rng.randint(0, 10)]]
        cases.append((n, edges))
    cases.append((4, [[0, 1, 1], [1, 2, 1], [0, 2, 1], [2, 3, 2]]))  # a triangle plus a pendant
    return cases


def oracle_max_flow(adj, s, t):
    # the value of a maximum flow is the capacity of a minimum cut, from the
    # definition: every set S with s in S and t outside it tried
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(adj)
    cap = [[0] * n for _ in range(n)]
    for u in range(n):
        for v, c in adj[u]:
            cap[u][v] += c
    best = None
    for mask in range(1 << n):
        if not (mask >> s & 1) or (mask >> t & 1):
            continue
        total = sum(
            cap[u][v] for u in range(n) for v in range(n) if (mask >> u & 1) and not (mask >> v & 1)
        )
        if best is None or total < best:
            best = total
    return best


def oracle_from_chunks(chunks):
    # sum(chunks[i] * 10**i): chunks least significant first
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(c * 10**i for i, c in enumerate(chunks))


def max_flow_exhaustive():
    # every 3-node digraph with capacities 0/1, every ordered (s, t)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    n = 3
    pairs = [(u, v) for u in range(n) for v in range(n)]
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        adj: list[list[list[int]]] = [[] for _ in range(n)]
        for (u, v), on in zip(pairs, bits, strict=True):
            if on and u != v:
                adj[u].append([v, 1])
        for s in range(n):
            for t in range(n):
                if s != t:
                    yield (adj, s, t)


def max_flow_cases(rng: random.Random) -> list[tuple]:
    # 2..6 nodes, capacities 0..3, parallel edges, s and t drawn apart
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(100):
        n = rng.randint(2, 6)
        adj: list[list[list[int]]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < 0.3:
                    adj[u].append([v, rng.randint(0, 3)])
                    if rng.random() < 0.1:
                        adj[u].append([v, rng.randint(0, 3)])  # parallel edge
        s, t = rng.sample(range(n), 2)
        cases.append((adj, s, t))
    return cases


def from_chunks_exhaustive():
    # digits 0, 1, 9, a chunk above the base (12) and True (1 == True)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return ((c,) for c in lists((0, 1, 9, 12, True), 0, 4))


def from_chunks_cases(rng: random.Random) -> list[tuple]:
    # mostly digits, some chunks above the base and negative ones: the value is
    # the polynomial for any integer chunks
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        chunks = [
            rng.randrange(10) if rng.random() < 0.7 else rng.choice((12, 99, -1, -(10**6)))
            for _ in range(rng.randint(0, 30))
        ]
        cases.append((chunks,))
    return cases


def from_chunks_worst(n, rng):
    # all nines: the accumulator is as large as it can get, the fold's per-step
    # big-int work at its peak; a random list is the same shape
    return [([9] * n,), ([rng.randrange(10) for _ in range(n)],)]


def oracle_largest_idempotent(n):
    # the largest a < n with a^2 == a (mod n) (Euler 407's M(n)); 0 for n < 2.
    # (6,) gives 4: the idempotents mod 6 are 0, 1, 3, 4
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return max((a for a in range(n) if (a * a - a) % n == 0), default=0)


IDEMPOTENT_WORST_SCALE = 64  # growth sizes past the replacement's 2048 cutover


def largest_idempotent_worst(n: int, rng: random.Random) -> list[tuple]:
    # the largest prime below 64 n: only 0 and 1 are idempotent, so the scan
    # pays every residue (~64 n steps), the replacement ~sqrt(64 n)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    v = IDEMPOTENT_WORST_SCALE * n - 1
    while v > 2 and any(v % d == 0 for d in range(2, math.isqrt(v) + 1)):
        v -= 1
    return [(v,)]


def oracle_column_agreement_pairs(rows):
    # over every pair of rows, the columns where both hold the same value
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(
        x == y for r, s in itertools.combinations(rows, 2) for x, y in zip(r, s, strict=True)
    )


def column_agreement_exhaustive():
    # every table of 0..4 rows and 0..2 columns over {0, 1}, and 3 rows over {0, 1, 2}
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for width in range(3):
        for rows in lists(tuple(itertools.product((0, 1), repeat=width)), 0, 4):
            yield ([list(r) for r in rows],)
    for rows in lists(tuple(itertools.product((0, 1, 2), repeat=2)), 3, 3):
        yield ([list(r) for r in rows],)


def column_agreement_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(200):
        width = rng.randint(0, 6)
        cases.append(
            (
                [
                    [rng.choice((-1, 0, 1, True, 7)) for _ in range(width)]
                    for _ in range(rng.randint(0, 12))
                ],
            )
        )
    return cases


def oracle_pairwise_gap_sum(a):
    # sum of |x - y| over every pair of items: the numerator of the Gini coefficient
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    return sum(abs(x - y) for x, y in itertools.combinations(a, 2))


def oracle_shortest_cover_length(s):
    # shortest prefix whose occurrences, overlaps allowed, cover every position of s:
    # "ababa" is covered by "aba" (3); "" is 0; s always covers itself
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(s)
    for c in range(1, n + 1):
        starts = [i for i in range(n - c + 1) if s[i : i + c] == s[:c]]
        if all(any(i <= p < i + c for i in starts) for p in range(n)):
            return c
    return 0


def shortest_cover_cases(rng: random.Random) -> list[tuple]:
    # overlapping copies of a short word (covered), some with one letter changed
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(200):
        word = "".join(rng.choice("ab") for _ in range(rng.randint(1, 6)))
        text = word
        while len(text) < 20:
            k = rng.randint(0, len(word) - 1)
            text += word[k:] if text.endswith(word[:k]) else word
        if rng.random() < 0.3:
            i = rng.randrange(len(text))
            text = text[:i] + rng.choice("abc") + text[i + 1 :]
        cases.append((text,))
    return cases


def oracle_interval_coloring(spans):
    # spans [start, end) in start order (ties in input order): each takes the
    # smallest color no earlier-placed span it overlaps holds
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    colors: list = [None] * len(spans)
    for i in sorted(range(len(spans)), key=lambda i: (spans[i][0], i)):
        start = spans[i][0]
        taken = [c for c, (_s, e) in zip(colors, spans, strict=True) if c is not None and e > start]
        colors[i] = min(c for c in range(len(spans)) if c not in taken)
    return colors


MILP_WORST_VARS = 16  # cap on the worst case's variables: the reference is 2^vars


def oracle_milp(c, A, b):
    # best c.x over x in {0, 1}^n with A.x <= b, None if no x is feasible
    # (rows and columns past the shorter side are ignored, like zip)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    best = None
    for mask in range(1 << len(c)):
        x = [(mask >> j) & 1 for j in range(len(c))]
        if all(
            sum(a * xj for a, xj in zip(row, x, strict=False)) <= bi
            for row, bi in zip(A, b, strict=False)
        ):
            value = sum(cj * xj for cj, xj in zip(c, x, strict=False))
            if best is None or value > best:
                best = value
    return best


def milp_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    for n in range(3):
        for c in itertools.product((-1, 2), repeat=n):
            for m in range(3):
                for A in itertools.product(itertools.product((-1, 0, 2), repeat=n), repeat=m):
                    for b in itertools.product((-1, 0, 2), repeat=m):
                        yield (list(c), [list(row) for row in A], list(b))


def milp_cases(rng: random.Random) -> list[tuple]:
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(200):
        n = rng.randint(0, 9)
        m = rng.randint(0, 4)
        cases.append(
            (
                [rng.randint(-3, 5) for _ in range(n)],
                [[rng.randint(-2, 3) for _ in range(n)] for _ in range(m)],
                [rng.randint(-3, 8) for _ in range(m)],
            )
        )
    return cases


def milp_worst(n: int, rng: random.Random) -> list[tuple]:
    # variables grow with n up to a cap: the reference enumerates 2^vars
    # assignments, branch and bound prunes the tree at the root (LP optimum
    # integral), so its cost stays polynomial where the reference explodes.
    v = min(n // 10 + 1, MILP_WORST_VARS)
    return [([1] * v, [[1] * v], [v // 2])]


def _primitive_relation(c) -> bool:
    """c is a candidate representative: primitive, first nonzero positive."""
    g = 0
    for ci in c:
        g = math.gcd(g, abs(ci))
    return g == 1 and next((ci for ci in c if ci), 0) > 0


def oracle_pslq(a):
    # the shortest primitive integer relation of a, by squared norm then
    # lexicographic: the smallest c != 0 with sum c_i a_i == 0, gcd(c) == 1 and
    # first nonzero > 0; [2, 3] gives [3, -2]; a lone nonzero value has none.
    # Every c of the box [-B, B]^n is visited for B = 1, 2, ...: any c outside it
    # has max-norm >= B + 1, so squared norm >= (B + 1)^2 and the scan can stop
    # once that exceeds the best. Over RELATION_LIMIT vectors it gives up: the
    # oracle also sees other specs' cases in cross-spec checks, and the box scan
    # is exponential.
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(a)
    if n == 0:
        return None
    if n == 1:
        return [1] if a[0] == 0 else None
    best = None
    bound = 1
    seen = 0
    while best is None or (bound + 1) ** 2 <= best[0]:
        for c in itertools.product(range(-bound, bound + 1), repeat=n):
            seen += 1
            if seen > RELATION_LIMIT:
                raise ValueError("integer relation search exceeds the case limit")
            if not _primitive_relation(c):
                continue
            if sum(ci * xi for ci, xi in zip(c, a, strict=True)) == 0:
                norm = sum(ci * ci for ci in c)
                if best is None or (norm, c) < (best[0], tuple(best[1])):
                    best = (norm, list(c))
        bound += 1
    return best[1]


def oracle_connected_components(n, edges):
    # label[i] = the smallest node of i's component in the undirected graph on
    # 0..n-1 (i itself when isolated); an edge with an end outside is ignored
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    adj: list[list[int]] = [[] for _ in range(n)]
    for a, b in edges:
        if 0 <= a < n and 0 <= b < n:
            adj[a].append(b)
            adj[b].append(a)
    out = []
    for start in range(n):
        low = start
        seen = {start}
        stack = [start]
        while stack:
            v = stack.pop()
            if v < low:
                low = v
            for w in adj[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        out.append(low)
    return out


def connected_components_exhaustive() -> Iterable[tuple]:
    # n up to 4, every list of up to 3 edges between its nodes (self loops and
    # repeats included)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pairs = tuple((a, b) for a in range(4) for b in range(4))
    for n in range(5):
        for es in lists(pairs, 0, 3):
            if all(a < n and b < n for a, b in es):
                yield (n, [list(e) for e in es])


def connected_components_cases(rng: random.Random) -> list[tuple]:
    # 1 == True as an end: a list indexes it as 1
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    cases = []
    for _ in range(300):
        n = rng.randint(0, 20)
        edges = []
        for _ in range(rng.randint(0, 24) if n else 0):
            ends = [rng.randrange(n), rng.randrange(n)]
            if n > 1:
                ends = [True if rng.random() < 0.1 else x for x in ends]
            edges.append(ends)
        cases.append((n, edges))
    return cases


def connected_components_worst(n: int, rng: random.Random) -> list[tuple]:
    # one long path, a star, the path reversed (each union merges into a growing
    # set: quick-find rescans all n nodes per edge) and random edges
    path = [[i, i + 1] for i in range(max(n - 1, 0))]
    return [
        (n, path),
        (n, [[0, i] for i in range(1, n)]),
        (n, path[::-1]),
        (n, [[rng.randrange(n), rng.randrange(n)] for _ in range(n)] if n else []),
    ]


def duplicate_cases(rng: random.Random) -> list[tuple]:
    # short lists over few values, then long lists of rows: a replacement may
    # compare short lists pairwise, so only the long ones reach its row path
    # quadfix false positive: reports O(n^3), but it builds a fixed number of short lists.
    pool = (0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan"))
    cases: list[tuple] = [
        ([rng.choice(pool) for _ in range(rng.randint(0, 12))],) for _ in range(300)
    ]

    # a list never equals a tuple, and list == finds a shared NaN by identity
    odd: tuple[object, ...] = ([1, 2], (1, 2), [True, 2], [NAN], [NAN], NAN, NAN, [[1]], [], 1)
    for _ in range(200):
        a: list[object] = [[i, 0] for i in range(2, rng.randint(24, 48))]
        for x in rng.sample(odd, rng.randint(0, 3)):
            a.insert(rng.randint(0, len(a)), x)
        cases.append((a,))
    return cases


def repeated_item_cases(rng: random.Random) -> list[tuple]:
    # short lists over few values, then long mostly distinct ones: a replacement
    # may scan short lists, so only the long ones reach its hashed path
    # quadfix false positive: reports O(n^3), but it builds a fixed number of short lists.
    pool = (0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan"))
    cases: list[tuple] = [
        ([rng.choice(pool) for _ in range(rng.randint(0, 12))],) for _ in range(300)
    ]

    odd: tuple[object, ...] = (
        True,
        NAN,
        NAN,
        UNHASHABLE,
        [1],
        {7},
        frozenset({7}),
        float("nan"),
        30,
        "a",
    )
    for _ in range(200):
        a: list[object] = list(range(1, rng.randint(24, 48)))
        for x in rng.sample(odd, rng.randint(0, 3)):
            a.insert(rng.randint(0, len(a)), x)
        cases.append((a,))
    return cases


def remove_occurrences_cases(rng: random.Random) -> list[tuple]:
    # 1 == True, a shared NaN object, a string and an unhashable list on either side
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan"))
    return [
        (
            [rng.choice(pool) for _ in range(rng.randint(0, 8))],
            [rng.choice(pool) for _ in range(rng.randint(0, 5))],
        )
        for _ in range(300)
    ]


def oracle_walsh_hadamard_transform(f):
    # W[a] = sum of f[x] * (-1)^popcount(a & x) over x < n, for every a < n:
    # [1, 2] -> [3, -1]; any length, as if padded with zeros to a power of two
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(f)
    out = []
    for a in range(n):
        total = 0
        for x in range(n):
            if bin(a & x).count("1") & 1:
                total -= f[x]
            else:
                total += f[x]
        out.append(total)
    return out


def walsh_hadamard_cases(rng: random.Random) -> list[tuple]:
    # lengths 0..20 over ints, bools, floats and an int whose + is off by one:
    # the butterfly adds in another order, so only exact ints may take it
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-10, -1, 0, 3, True, 0.5, 0.1, OffsetInt(1))
    return [([rng.choice(pool) for _ in range(rng.randint(0, 20))],) for _ in range(300)]


def oracle_travelling_salesman(dist):
    # the cheapest closed tour through every node: the minimum over every cyclic
    # order p of dist[p[0]][p[1]] + ... + dist[p[-1]][p[0]], directed costs, no
    # node gives 0: [[0, 1, 9], [9, 0, 1], [1, 9, 0]] gives 3 (0 -> 1 -> 2 -> 0)
    # quadfix false positive: an oracle is the brute-force reference definition
    # by design: it is the slow side everything else is checked against.
    n = len(dist)
    tours = ((0, *rest) for rest in itertools.permutations(range(1, n)))
    return min(sum(dist[p[i - 1]][p[i]] for i in range(n)) for p in tours) if n else 0


def travelling_salesman_exhaustive():
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    mats = [[], *square_matrices((-2, -1, 0, 1, 2), 1), *square_matrices((-1, 0, 1, 2), 2)]
    return ((d,) for d in mats + square_matrices((0, 1), 3))


def travelling_salesman_cases(rng: random.Random) -> list[tuple]:
    # directed costs with any diagonal, up to 8 nodes: the subset table starts at 7
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    pool = (-3, 0, 1, 2, 5, 9, 40, True, False)
    sizes = [rng.randint(0, 6) for _ in range(120)] + [7] * 20 + [8] * 5
    return [([[rng.choice(pool) for _ in range(n)] for _ in range(n)],) for n in sizes]


def travelling_salesman_worst(n: int, rng: random.Random) -> list[tuple]:
    # (d - 1)! tours: the number of nodes grows with log n to stay runnable (n = 200 gives 8)
    # quadfix false positive: a spec input generator or oracle helper: it builds the
    # fixed, small test cases the oracles check, never runs on the analysed program.
    return [(random_matrix(n.bit_length(), rng),)]


SPECS: dict[str, Spec] = {
    "nearest": Spec(
        "nearest",
        1,
        "index of nearest strictly smaller element to the left, or -1",
        oracle_nearest,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "window": Spec(
        "window",
        2,
        "maximum of every window of size k (k >= 1)",
        oracle_window,
        lambda: ((a, k) for a in lists((-1, 0, 1), 0, 6) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
    ),
    "histogram": Spec(
        "histogram",
        1,
        "largest rectangle under a histogram of heights >= 0",
        oracle_histogram,
        lambda: ((h,) for h in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.randint(0, 20) for _ in range(rng.randint(0, 25))],) for _ in range(200)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(nonneg=True),
    ),
    "duplicate": Spec(
        "duplicate",
        1,
        "does any pair i < j satisfy a[i] == a[j]? (any objects)",
        oracle_duplicate,
        # 1 == True, a shared NaN object, a string and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 4)),
        duplicate_cases,
        lambda n, rng: [
            (list(range(n)),),
            (list(range(n, 0, -1)),),
            (rng.sample(range(10 * n), n),),
        ],
        guarded=True,
    ),
    "two_sum": Spec(
        "two_sum",
        2,
        "first pair i < j (by i, then j) with a[i] + a[j] == t, or None",
        oracle_two_sum,
        lambda: itertools.chain(
            ((a, t) for a in lists((-1, 0, 1, 2), 0, 5) for t in range(-2, 5)),
            # an int subclass whose + is off by one: an isinstance guard computes wrong
            [([1, OffsetInt(1)], 3)],
        ),
        # floats: t - x == y does not imply x + y == t, so exactness is tested
        lambda rng: [
            (
                [
                    rng.choice((-2, -1, 0, 1, 2, True, 0.1, 0.2, 0.3, 1e16))
                    for _ in range(rng.randint(0, 8))
                ],
                rng.choice((-1, 0, 1, 2, 3, 0.3, 0.1 + 0.2, 1e16, 1e16 + 2)),
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s, -1) for s in shapes(n, rng)],  # values >= 0: no pair
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "unique": Spec(
        "unique",
        1,
        "first occurrences in order, under list membership (`is` or ==)",
        oracle_unique,
        # 1 == True, a shared NaN object, a string and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 4)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(list(range(n)),), (rng.sample(range(10 * n), n),)],
    ),
    "filter_notin": Spec(
        "filter_notin",
        2,
        "items of a absent from the list b, in order, under list membership (`is` or ==)",
        oracle_filter_notin,
        # 1 == True, a shared NaN object, a string and an unhashable list on either side
        lambda: (
            (a, b)
            for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 3)
            for b in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 2)
        ),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
            )
            for _ in range(300)
        ],
        # no item of a is in b: every membership test scans all of b
        lambda n, rng: [(list(range(n)), list(range(n, 2 * n)))],
        ProofDomain(with_list=True),
        timed=True,
    ),
    "concat_reversed": Spec(
        "concat_reversed",
        1,
        "chunks joined last to first: x_n ++ ... ++ x_1, each chunk in its own order",
        oracle_concat_reversed,
        # empty and one- or two-item chunks, up to 3 of them: order across and inside chunks
        lambda: (([list(c) for c in chunks],) for chunks in lists(((), (0,), (1,), (0, 1)), 0, 3)),
        lambda rng: [
            (
                [
                    [rng.randint(-5, 5) for _ in range(rng.randint(0, 4))]
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        # many one-item chunks: a copying prepend moves the whole accumulator every step
        lambda n, rng: [([[i] for i in range(n)],)],
        ProofDomain(nested=True),
        timed=True,
    ),
    "drain": Spec(
        "drain",
        1,
        "sum of a queue consumed front to back (float order matters)",
        oracle_drain,
        lambda: ((a,) for a in lists((1, 0.1, 0.2, 0.3), 0, 4)),
        lambda rng: [
            ([rng.choice((-1, 0, 1, 0.1, 0.2, 0.3, 1e16)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "window_sum": Spec(
        "window_sum",
        2,
        "sum() of every window of size k (k >= 1)",
        oracle_window_sum,
        lambda: itertools.chain(
            ((a, k) for a in lists((-1, 1, 0.1, 1e16), 0, 5) for k in range(1, len(a) + 2)),
            # an int subclass whose + and - are off by one: an isinstance guard is wrong
            [([OffsetInt(1), OffsetInt(1)], 1)],
        ),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in (
                [
                    rng.choice((-10, -1, 0, 3, True, 0.1, 0.7, 1e16))
                    for _ in range(rng.randint(0, 30))
                ]
                for _ in range(300)
            )
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
        guarded=True,
    ),
    "interleave": Spec(
        "interleave",
        1,
        "components of interleaving labels (a..b..a..b), as smallest position",
        oracle_interleave,
        lambda: ((a,) for a in lists((0, 1, 2), 0, 7)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, 3, 4, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 10))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "sliding_window_min": Spec(
        "sliding_window_min",
        2,
        "minimum of every window of size k (k >= 1)",
        oracle_sliding_window_min,
        lambda: ((a, k) for a in lists((-1, 0, 1), 0, 6) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
    ),
    "merge_two_sorted_lists": Spec(
        "merge_two_sorted_lists",
        2,
        "merge two sorted lists into one sorted list",
        oracle_merge_two_sorted_lists,
        lambda: itertools.product(sorted_lists((-1, 0, 1), 0, 6), repeat=2),
        lambda rng: [
            (
                sorted([rng.randint(-10, 10) for _ in range(rng.randint(0, 10))]),
                sorted([rng.randint(-10, 10) for _ in range(rng.randint(0, 10))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                sorted([rng.randint(-10, 10) for _ in range(n)]),
                sorted([rng.randint(-10, 10) for _ in range(n)]),
            )
            for _ in range(5)
        ],
        ProofDomain(with_list=True),
    ),
    "prefix_max": Spec(
        "prefix_max",
        1,
        "running maximum of a",
        oracle_prefix_max,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "majority_vote": Spec(
        "majority_vote",
        1,
        "element occurring more than n/2 times, or None",
        oracle_majority_vote,
        lambda: itertools.chain(
            ((a,) for a in lists((-1, 0, 1), 0, 6)),
            # a shared NaN: list.count matches it by identity, `==` never does
            [([NAN],), ([NAN, NAN, 1],)],
        ),
        lambda rng: [
            ([rng.choice((-2, -1, 0, 1, 2)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "cycle_detection": Spec(
        "cycle_detection",
        1,
        "start of cycle in functional graph i -> a[i] (Floyd tortoise/hare)",
        oracle_cycle_detection,
        lambda: (
            (list(a),)
            for n in range(0, 7)
            for a in ([] if n == 0 else itertools.product(range(n), repeat=n))
        ),
        # values in -2..n+1: a walk can leave the range (oracle: -1)
        lambda rng: [
            ([rng.randrange(-2, n + 2) for _ in range(n)],) for n in range(1, 12) for _ in range(30)
        ],
        lambda n, rng: [([rng.randrange(n) for _ in range(n)],) for _ in range(5)],
    ),
    # before counting_sort: identify() takes the first match, and a generic
    # sort also passes counting_sort's int cases
    "comparison_sort": Spec(
        "comparison_sort",
        1,
        "sorted copy of a list of mutually comparable items (int, float, str, tuple)",
        oracle_comparison_sort,
        comparison_sort_exhaustive,
        comparison_sort_cases,
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        items=ItemOrder.TOTAL,
    ),
    "counting_sort": Spec(
        "counting_sort",
        1,
        "sorted copy of bounded-integer list via counting sort",
        oracle_counting_sort,
        # negatives needed to catch the no-offset decoy (IndexError)
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 20))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng, low=-10)],
    ),
    "next_greater_element": Spec(
        "next_greater_element",
        1,
        "next greater element to the right for each index; -1 if none",
        oracle_next_greater_element,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 15))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "levenshtein": Spec(
        "levenshtein",
        2,
        "edit distance: insertions, deletions, substitutions",
        oracle_levenshtein,
        lambda: ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
        lambda rng: (
            [
                (
                    bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                    bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                )
                for _ in range(300)
            ]
            + edit_inputs(rng)
        ),
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
        ProofDomain(nested=True),
    ),
    "levenshtein_coarse": Spec(
        "levenshtein_coarse",
        2,
        "number of differing 64-element blocks",
        oracle_levenshtein_coarse,
        lambda: itertools.chain(
            ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
            # a missing position is not a None element: [None] against [] differs in one block
            [([None], []), ([], [None]), ([None, None], [None])],
        ),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 200))]),
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 200))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
        ProofDomain(nested=True),
    ),
    "hamming_distance": Spec(
        "hamming_distance",
        2,
        "Hamming distance over equal-length byte sequences",
        oracle_hamming_distance,
        lambda: (
            (a, b)
            for a in lists(bytes([0, 1]), 0, 4)
            for b in lists(bytes([0, 1]), 0, 4)
            if len(a) == len(b)
        ),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for n in range(1, 15)
            for _ in range(30)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
        ProofDomain(nested=True),
    ),
    "ascii_valid": Spec(
        "ascii_valid",
        1,
        "is every byte below 0x80 (strict US-ASCII, high bit clear)?",
        oracle_ascii_valid,
        # the ASCII edge (0x7F / 0x80), zero, a letter and the top byte, up to 4 long
        lambda: ((bytes(a),) for a in lists((0x00, 0x41, 0x7F, 0x80, 0xFF), 0, 4)),
        # mostly ASCII with at most one high byte somewhere: the early-exit position varies
        lambda rng: [
            (_ascii_buffer(rng, rng.randint(0, 64), rng.random() < 0.5),) for _ in range(300)
        ],
        # all ASCII: no early exit, every byte is read
        lambda n, rng: [(_ascii_buffer(rng, n, False),)],
    ),
    "levenshtein_similarity": Spec(
        "levenshtein_similarity",
        2,
        "normalised Levenshtein similarity (1 − dist/max_len)",
        oracle_levenshtein_similarity,
        lambda: ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
        lambda rng: (
            [
                (
                    bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                    bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                )
                for _ in range(300)
            ]
            + edit_inputs(rng)
        ),
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
        ProofDomain(nested=True),
    ),
    "reversal_distance": Spec(
        "reversal_distance",
        1,
        "fewest signed reversals sorting a signed permutation of 1..n",
        oracle_reversal_distance,
        lambda: ((p,) for p in signed_perms(0, 5)),
        lambda rng: [
            ([x * rng.choice((1, -1)) for x in rng.sample(range(1, 7), 6)],) for _ in range(300)
        ],
        lambda n, rng: [
            (list(range(1, n + 1)),),
            (list(range(-n, 0)),),
            # (+2 +1) +3 (+5 +4) +6 ...: one hurdle per triple
            ([3 * (i // 3) + (2, 1, 3)[i % 3] if i < n - n % 3 else i + 1 for i in range(n)],),
            ([x * rng.choice((1, -1)) for x in rng.sample(range(1, n + 1), n)],),
            (rng.sample(range(1, n + 1), n),),
        ],
    ),
    "edge_components": Spec(
        "edge_components",
        1,
        "seeds sharing an edge, transitively, as smallest seed index",
        oracle_edge_components,
        lambda: (
            (list(e),)
            for e in lists(
                tuple(c for r in range(4) for c in itertools.combinations(range(3), r)), 0, 4
            )
        ),
        # 1 == True and a shared NaN object: dict keys and `in` must agree
        lambda rng: [
            (
                [
                    [rng.choice((0, 1, 2, 3, 4, 5, True, NAN)) for _ in range(rng.randint(0, 3))]
                    for _ in range(rng.randint(0, 10))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            ([[i, i + 1] for i in range(n)],),
            ([[n - i, n - i + 1] for i in range(n)],),
            ([[0, i] for i in range(n)],),
            ([[i] for i in range(n)],),
            ([[rng.randrange(n), rng.randrange(n)] for _ in range(n)],),
        ],
    ),
    "tree_distance_sums": Spec(
        "tree_distance_sums",
        1,
        "per node of a parent-array tree, sum of distances to all nodes",
        oracle_tree_distance_sums,
        lambda: ((p,) for p in parent_arrays(0, 7)),
        lambda rng: [
            ([-1] + [rng.randrange(i) for i in range(1, n)],)
            for n in range(1, 20)
            for _ in range(15)
        ],
        lambda n, rng: [(t,) for t in tree_shapes(n, rng)],
    ),
    "paint_spans": Spec(
        "paint_spans",
        1,
        "owner of each byte: first span (off, size) covering it, or -1",
        oracle_paint_spans,
        lambda: ((s,) for s in lists(tuple((o, z) for o in range(3) for z in range(3)), 0, 3)),
        lambda rng: [
            ([(rng.randint(0, 10), rng.randint(0, 6)) for _ in range(rng.randint(0, 8))],)
            for _ in range(300)
        ],
        lambda n, rng: [
            ([(0, n)] * n,),
            ([(i, n - i) for i in range(n)],),
            ([(n - 1 - i, i + 1) for i in range(n)],),
            ([(i, 1) for i in range(n)],),
            ([(rng.randrange(n), rng.randint(0, n)) for _ in range(n)],),
        ],
    ),
    "overlap_count": Spec(
        "overlap_count",
        1,
        "per window (start, width >= 1), how many others it intersects",
        oracle_overlap_count,
        lambda: ((w,) for w in lists(tuple((s, v) for s in range(3) for v in (1, 2)), 0, 4)),
        lambda rng: [
            ([(rng.randint(-5, 10), rng.randint(1, 6)) for _ in range(rng.randint(0, 15))],)
            for _ in range(300)
        ],
        lambda n, rng: [
            ([(0, n)] * n,),
            ([(i, n) for i in range(n)],),
            ([(i, 1) for i in range(n)],),
            ([(i, n - 2 * i) for i in range(n // 2)] * 2,),
            ([(rng.randrange(n), rng.randint(1, n)) for _ in range(n)],),
        ],
    ),
    "subtree_shapes": Spec(
        "subtree_shapes",
        2,
        "per node, smallest node with the same labelled ordered subtree",
        oracle_subtree_shapes,
        lambda: ((p, lab) for p in parent_arrays(0, 5) for lab in lists((0, 1), len(p), len(p))),
        lambda rng: (
            [
                (p, [rng.randint(0, 1) for _ in p])
                for p in (
                    [-1] + [rng.randrange(i) for i in range(1, rng.randint(1, 12))]
                    for _ in range(150)
                )
            ]
            + [gadget_tree(rng) for _ in range(150)]
        ),
        lambda n, rng: [(t, [0] * n) for t in tree_shapes(n, rng)],
        ProofDomain(with_list=True),
    ),
    "centered": Spec(
        "centered",
        1,
        "each element minus the mean of all elements",
        oracle_centered,
        lambda: ((a,) for a in lists((1, -1, 0.1, 0.7, True), 0, 4)),
        # floats: sum() rounding (compensated on 3.12+) must match exactly
        lambda rng: [
            ([rng.choice((-3, 0, 2, 0.1, 0.2, 0.3, 1e16)) for _ in range(rng.randint(1, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "pareto_front": Spec(
        "pareto_front",
        1,
        "indices of points (x, y) no other point dominates",
        oracle_pareto_front,
        lambda: ((p,) for p in lists(tuple((x, y) for x in range(3) for y in range(3)), 0, 4)),
        lambda rng: [
            (
                [
                    (rng.randint(0, 5), rng.choice((0, 1, 2.5, 3, NAN)))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            ([(i, n - i) for i in range(n)],),
            ([(i, i) for i in range(n)],),
            ([(1, 1)] * n,),
            ([(i % 2, (i + 1) % 2) for i in range(n)],),
            ([(rng.randint(0, 50), rng.randint(0, 50)) for _ in range(n)],),
        ],
    ),
    "tri_pairs": Spec(
        "tri_pairs",
        1,
        "number of index pairs 0 <= k <= j < n (the triangular number n(n+1)/2)",
        oracle_tri_pairs,
        lambda: ((n,) for n in range(-3, 9)),
        lambda rng: [(rng.randint(-6, 90),) for _ in range(300)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "tri_pairs_incl": Spec(
        "tri_pairs_incl",
        1,
        "number of index pairs 0 <= k <= j <= n ((n+1)(n+2)/2)",
        oracle_tri_pairs_incl,
        lambda: ((n,) for n in range(-3, 9)),
        lambda rng: [(rng.randint(-6, 90),) for _ in range(300)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "prefix_sums": Spec(
        "prefix_sums",
        1,
        "sum() of every prefix of a",
        oracle_prefix_sums,
        lambda: ((a,) for a in lists((-1, 1, 0.1, 1e16), 0, 5)),
        lambda rng: [
            (
                [
                    rng.choice((-10, -1, 0, 3, True, 0.1, 0.7, 1e16))
                    for _ in range(rng.randint(0, 30))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "suffix_max": Spec(
        "suffix_max",
        1,
        "maximum of every suffix of a",
        oracle_suffix_max,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "prefix_min": Spec(
        "prefix_min",
        1,
        "running minimum of a",
        oracle_prefix_min,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "filter_in": Spec(
        "filter_in",
        2,
        "items of a present in the list b, in order, under list membership (`is` or ==)",
        oracle_filter_in,
        # 1 == True, a shared NaN object, a string and an unhashable list on either side
        lambda: (
            (a, b)
            for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 3)
            for b in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 2)
        ),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
            )
            for _ in range(300)
        ],
        # every item of a is in b, at its end: every membership test scans all of b
        lambda n, rng: [(list(range(n)), list(range(n)))],
        ProofDomain(with_list=True),
        timed=True,
    ),
    "subset_check": Spec(
        "subset_check",
        2,
        "is every item of a in the list b? (list membership: `is` or ==)",
        oracle_subset_check,
        # 1 == True, a shared NaN object, a string and an unhashable list on either side
        lambda: (
            (a, b)
            for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 3)
            for b in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 2)
        ),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 6))
                ],
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
            )
            for _ in range(300)
        ],
        # every item of a is the last of b: all the tests succeed and scan all of b
        lambda n, rng: [([n - 1] * n, list(range(n)))],
        ProofDomain(with_list=True),
        timed=True,
    ),
    "count_each": Spec(
        "count_each",
        1,
        "for every item, how often it occurs in the list (list.count: `is` or ==)",
        oracle_count_each,
        # 1 == True, a shared NaN object, a string and an unhashable list. The string
        # comes first: the first case after [] must not be [0], a cycle that other
        # specs' oracles (tree_distance_sums) follow until memory runs out
        lambda: ((a,) for a in lists(("a", 0, 1, True, NAN, UNHASHABLE), 0, 4)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(list(range(n)),)],
        timed=True,
    ),
    "normalized": Spec(
        "normalized",
        1,
        "each element divided by the sum of all elements",
        oracle_normalized,
        # a zero sum raises in the oracle: the inputs keep the sum nonzero
        lambda: ((a,) for a in lists((1, -1, 0, 0.1, 0.7, True), 0, 4) if not a or sum(a) != 0),
        # floats: sum() rounding (compensated on 3.12+) must match exactly
        lambda rng: [
            (a,)
            for a in (
                [rng.choice((-3, 0, 2, 0.1, 0.2, 0.3, 1e16)) for _ in range(rng.randint(0, 12))]
                for _ in range(300)
            )
            if not a or sum(a) != 0
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng, 1)],
    ),
    "min_shifted": Spec(
        "min_shifted",
        1,
        "each element minus the minimum of all elements",
        oracle_min_shifted,
        lambda: ((a,) for a in lists((1, -1, 0, 0.1, 0.7, True), 0, 4)),
        lambda rng: [
            ([rng.choice((-3, 0, 2, 0.1, 0.2, 0.3, 1e16)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "max_scaled": Spec(
        "max_scaled",
        1,
        "each element divided by the maximum of all elements",
        oracle_max_scaled,
        # a zero maximum raises in the oracle: the inputs keep the maximum nonzero
        lambda: ((a,) for a in lists((1, -1, 0, 0.1, 0.7, True), 0, 4) if not a or max(a) != 0),
        lambda rng: [
            (a,)
            for a in (
                [rng.choice((-3, 0, 2, 0.1, 0.2, 0.3, 1e16)) for _ in range(rng.randint(0, 12))]
                for _ in range(300)
            )
            if not a or max(a) != 0
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng, 1)],
    ),
    "single_sum": Spec(
        "single_sum",
        3,
        "sum of f(k, j) over the index pairs 0 <= k < n, k <= j < g(k)",
        oracle_single_sum,
        lambda: ((n, g, f) for n in range(-3, 6) for g in G_ROWS for f in F_TERMS),
        lambda rng: [
            (
                rng.randint(-3, 14),
                stair_from_bounds(tuple(rng.randint(-2, 16) for _ in range(6))),
                F_TERMS[rng.randrange(len(F_TERMS))],
            )
            for _ in range(300)
        ],
        # rows of constant width: ~n terms, k growing down the rows, so the
        # rescan's recomputed prefix sums cost ~n per term in C builtins
        lambda n, rng: [(n, stair_worst, term_worst)],
        ProofDomain(with_int=True, with_funcs=True),
        timed=True,
    ),
    "max_profit": Spec(
        "max_profit",
        1,
        "best a[j] - a[i] over i < j, floored at 0 (no trade)",
        oracle_max_profit,
        lambda: ((a,) for a in lists((-1, 0, 1, 2), 0, 5)),
        lambda rng: [
            ([rng.choice((-10, -3, 0, 1, 7, True, 10)) for _ in range(rng.randint(0, 30))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "max_subarray": Spec(
        "max_subarray",
        1,
        "largest sum of a non-empty contiguous run; 0 for the empty list",
        oracle_max_subarray,
        lambda: ((a,) for a in lists((-1, 0, 1, 2), 0, 5)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "subarray_sum_k": Spec(
        "subarray_sum_k",
        2,
        "number of non-empty contiguous runs whose sum is k",
        oracle_subarray_sum_k,
        lambda: ((a, k) for a in lists((-1, 0, 1, 2), 0, 4) for k in range(-2, 4)),
        lambda rng: [
            (a, rng.randint(-5, 5))
            for a in ([rng.randint(-3, 3) for _ in range(rng.randint(0, 20))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "pair_count_diff": Spec(
        "pair_count_diff",
        2,
        "number of index pairs i < j with a[j] - a[i] == k",
        oracle_pair_count_diff,
        lambda: ((a, k) for a in lists((0, 1, 2, 3), 0, 4) for k in range(-2, 3)),
        lambda rng: [
            (a, rng.randint(-4, 4))
            for a in ([rng.randint(-4, 4) for _ in range(rng.randint(0, 20))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "longest_consecutive": Spec(
        "longest_consecutive",
        1,
        "longest run x, x + 1, ... of values present in the list; repeats count once",
        oracle_longest_consecutive,
        lambda: ((a,) for a in lists((0, 1, 2, 3), 0, 5)),
        lambda rng: [
            ([rng.randint(-6, 6) for _ in range(rng.randint(0, 20))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "prepend_build": Spec(
        "prepend_build",
        1,
        "string built by prepending each piece in turn: x_n + ... + x_1",
        oracle_prepend_build,
        lambda: ((a,) for a in lists(("", "a", "bc"), 0, 4)),
        lambda rng: [
            (["".join(rng.choice("abc") for _ in range(rng.randint(0, 3))) for _ in range(12)],)
            for _ in range(300)
        ],
        # many long pieces: a copying prepend moves the whole accumulator every step
        lambda n, rng: [(["x" * 16] * n,)],
        ProofDomain(nested=True),
        timed=True,
    ),
    "convolution": Spec(
        "convolution",
        4,
        "sum of f(n - m) * g(m) over the window -M <= m <= M; 0 when M < 0",
        oracle_convolution,
        lambda: (
            (n, M, f, g) for n in range(-3, 4) for M in range(-2, 4) for f in CONV_F for g in CONV_G
        ),
        lambda rng: [
            (
                rng.randint(-6, 6),
                rng.randint(-3, 8),
                CONV_F[rng.randrange(len(CONV_F))],
                CONV_G[rng.randrange(len(CONV_G))],
            )
            for _ in range(300)
        ],
        # a window of ~n terms: the cost is the 2M + 1 calls of f and g
        lambda n, rng: [(0, n, conv_ramp, conv_shift)],
        ProofDomain(nested=True),
    ),
    "convolution_delta": Spec(
        "convolution_delta",
        4,
        "(f * g)(n + 1) - (f * g)(n) over the window -M <= m <= M, as one sum",
        oracle_convolution_delta,
        lambda: (
            (n, M, f, g) for n in range(-3, 4) for M in range(-2, 4) for f in CONV_F for g in CONV_G
        ),
        lambda rng: [
            (
                rng.randint(-6, 6),
                rng.randint(-3, 8),
                CONV_F[rng.randrange(len(CONV_F))],
                CONV_G[rng.randrange(len(CONV_G))],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(0, n, conv_ramp, conv_shift)],
        ProofDomain(nested=True),
    ),
    "lis_length": Spec(
        "lis_length",
        1,
        "length of the longest strictly increasing subsequence",
        oracle_lis_length,
        lambda: ((a,) for a in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.choice((-3, 0, 1, 2, 5, 0.5, True, NAN)) for _ in range(rng.randint(0, 25))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "count_inversions": Spec(
        "count_inversions",
        1,
        "number of pairs i < j with a[i] > a[j]",
        oracle_count_inversions,
        lambda: ((a,) for a in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.choice((-3, 0, 1, 2, 5, 0.5, True, NAN)) for _ in range(rng.randint(0, 25))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "min_pair_diff": Spec(
        "min_pair_diff",
        1,
        "smallest |a[j] - a[i]| over i < j; None without a pair",
        oracle_min_pair_diff,
        lambda: ((a,) for a in lists((-1, 0, 2, 5), 0, 5)),
        lambda rng: [
            ([rng.choice((-7, 0, 1, 3, 10, 0.5, True)) for _ in range(rng.randint(0, 20))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "substring_all": Spec(
        "substring_all",
        2,
        "every start of the pattern in the text, overlapping matches included",
        oracle_substring_all,
        lambda: (
            ("".join(t), "".join(u))
            for n in range(7)
            for t in itertools.product("ab", repeat=n)
            for m in range(4)
            for u in itertools.product("ab", repeat=m)
        ),
        lambda rng: [
            (
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 4))),
            )
            for _ in range(300)
        ],
        # long text, long pattern that almost matches: a naive scan compares most of it each time
        lambda n, rng: [
            ("a" * n, "a" * (n // 2 - 1) + "b"),
            ("a" * n, "a" * (n // 2)),
            ("ab" * (n // 2), "ab" * (n // 4) + "c"),
        ],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "longest_palindrome": Spec(
        "longest_palindrome",
        1,
        "length of the longest palindromic substring",
        oracle_longest_palindrome,
        lambda: (("".join(t),) for n in range(9) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("a" * (n // 2) + "b" + "a" * (n // 2),),
            ("".join(rng.choice("ab") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
    ),
    "ncr": Spec(
        "ncr",
        2,
        "binomial coefficient C(n, r) for 0 <= r <= n",
        oracle_ncr,
        lambda: ((n, r) for n in range(9) for r in range(n + 1)),
        lambda rng: [(n, rng.randint(0, n)) for n in (rng.randint(0, 60) for _ in range(300))],
        lambda n, rng: [(n, n // 2), (n, n), (n, 1), (2 * n, n)],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "factorial": Spec(
        "factorial",
        1,
        "factorial n! for integers n >= 0",
        oracle_factorial,
        lambda: ((n,) for n in range(12)),
        # past factorial_tree's 512-factor gate, so the verifier runs its pairwise products
        lambda rng: [(rng.randint(0, 200),) for _ in range(300)] + [(rng.randint(513, 600),)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
    ),
    "primes_upto": Spec(
        "primes_upto",
        1,
        "every prime p <= n in ascending order",
        oracle_primes_upto,
        lambda: ((n,) for n in range(60)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(200)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
    ),
    "transitive_closure": Spec(
        "transitive_closure",
        1,
        "transitive closure of a 0/1 adjacency matrix: reach[i][j] iff a path of >= 1 edges",
        oracle_transitive_closure,
        lambda: ((g,) for n in range(4) for g in square_matrices((0, 1), n)),
        lambda rng: [(random_graph(n, rng),) for n in range(13) for _ in range(20)],
        # n cells: a cycle plus random chords, the closure fills the whole matrix
        lambda n, rng: [(cycle_with_chords(math.isqrt(n), rng),)],
        ProofDomain(nested=True),
        timed=True,
    ),
    "floyd_warshall": Spec(
        "floyd_warshall",
        1,
        "all-pairs shortest paths of a distance matrix with a zero diagonal and no negative weights",
        oracle_floyd_warshall,
        lambda: ((d,) for n in range(4) for d in zero_diagonal_dists((1, 2, math.inf), n)),
        lambda rng: [(random_dist(n, rng),) for n in range(10) for _ in range(20)],
        lambda n, rng: [(random_dist(math.isqrt(n), rng),)],  # n cells
        ProofDomain(nested=True),
        timed=True,
    ),
    "matrix_multiply": Spec(
        "matrix_multiply",
        2,
        "product C = A * B of two square integer matrices",
        oracle_matrix_multiply,
        lambda: itertools.chain(
            [([], [])],
            (
                (a, b)
                for a in square_matrices((-1, 0, 2), 1)
                for b in square_matrices((-1, 0, 2), 1)
            ),
            ((a, b) for a in square_matrices((0, 1), 2) for b in square_matrices((0, 1), 2)),
        ),
        lambda rng: (
            [(random_matrix(n, rng), random_matrix(n, rng)) for n in range(10) for _ in range(20)]
            # matmul_kronecker packs from 16 rows (odd 17 too); 2^130 entries take its wide branch
            + [(random_matrix(n, rng), random_matrix(n, rng)) for n in (16, 17)]
            + [(wide_matrix(16, rng), wide_matrix(16, rng))]
        ),
        # n cells per matrix
        lambda n, rng: [(random_matrix(math.isqrt(n), rng), random_matrix(math.isqrt(n), rng))],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "max_subarray_ninf": Spec(
        "max_subarray_ninf",
        1,
        "largest sum of a non-empty contiguous run; -inf for the empty list",
        oracle_max_subarray_ninf,
        lambda: ((a,) for a in lists((-1, 0, 1, 2), 0, 5)),
        lambda rng: [
            (
                [
                    rng.choice((-10, -3, 0, 1, 7, True, 10, 0.5, -1.5))
                    for _ in range(rng.randint(0, 30))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "max_product": Spec(
        "max_product",
        1,
        "largest product of a non-empty contiguous run; -inf for the empty list",
        oracle_max_product,
        lambda: ((a,) for a in lists((-2, -1, 0, 1, 2), 0, 5)),
        lambda rng: [
            (
                [
                    rng.choice((-3, -1, 0, 1, 2, True, 3, 0.5, -1.5))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "closest_pair": Spec(
        "closest_pair",
        1,
        "smallest |a[i] - a[j]| over i < j; inf without a pair",
        oracle_closest_pair,
        lambda: ((a,) for a in lists((-1, 0, 2, 5), 0, 5)),
        lambda rng: [
            ([rng.choice((-7, 0, 1, 3, 10, 0.5, True)) for _ in range(rng.randint(0, 20))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "longest_palindrome_str": Spec(
        "longest_palindrome_str",
        1,
        "the longest palindromic substring, the leftmost on a tie",
        oracle_palindrome_str,
        lambda: (
            ("".join(t),)
            for n in range(9)
            for t in itertools.product("ab#" if n < 7 else "ab", repeat=n)
        ),
        lambda rng: [
            ("".join(rng.choice("abc#") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("a" * (n // 2) + "b" + "a" * (n // 2),),
            ("".join(rng.choice("ab") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "pascal_table": Spec(
        "pascal_table",
        1,
        "Pascal's triangle as an (n + 1) x (n + 1) table, zeros above the diagonal",
        oracle_pascal_table,
        lambda: ((n,) for n in range(13)),
        # one past pascal_rows' 256 gate, so the verifier runs its row additions
        lambda rng: [(rng.randint(0, 40),) for _ in range(100)] + [(rng.randint(256, 260),)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "coprime_pairs": Spec(
        "coprime_pairs",
        1,
        "every pair 1 <= i < j <= n with no common divisor above 1, by i then j",
        oracle_coprime_pairs,
        lambda: ((n,) for n in range(25)),
        # one past coprime_sieve's 128 gate, so the verifier runs the sieve
        lambda rng: [(rng.randint(0, 60),) for _ in range(60)] + [(rng.randint(128, 140),)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "congruent_pairs": Spec(
        "congruent_pairs",
        2,
        "every index pair i < j whose values differ by a multiple of a non-zero modulus",
        oracle_congruent_pairs,
        lambda: ((a, m) for a in lists((-2, -1, 0, 1, 2, 3), 0, 4) for m in (1, 2, 3, -2)),
        lambda rng: [
            (
                [
                    rng.choice((-7, -1, 0, 1, 2, 5, 8, True, 0.5, 2.5))
                    for _ in range(rng.randint(0, 20))
                ],
                rng.choice((1, 2, 3, 4, -3, 7)),
            )
            for _ in range(300)
        ],
        # distinct residues: no output, so only the pair scan itself is measured
        lambda n, rng: [(list(range(n)), n * n + 1)],
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "goldbach_pairs": Spec(
        "goldbach_pairs",
        1,
        "every (p, q) with p <= q prime and p + q == n, by p",
        oracle_goldbach_pairs,
        lambda: ((n,) for n in range(40)),
        lambda rng: [(rng.randint(0, 300),) for _ in range(60)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "convex_hull": Spec(
        "convex_hull",
        1,
        "convex hull vertices counter-clockwise from the least point, no three points collinear",
        oracle_convex_hull,
        hull_exhaustive,
        hull_cases,
        # every point is a vertex: a wrap walks all of them, n scans each
        lambda n, rng: [([(i, i * i) for i in range(n)],)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "distance_matrix": Spec(
        "distance_matrix",
        1,
        "squared Euclidean distance between every two points of a list",
        oracle_distance_matrix,
        lambda: (
            (list(ps),)
            for k in range(4)
            for ps in itertools.product(itertools.product((-1, 0, 2), repeat=2), repeat=k)
        ),
        lambda rng: (
            [
                (
                    [
                        (rng.choice((-3, 0, 1, 4, 0.5, True)), rng.choice((-2, 0, 2, 3, 1.5)))
                        for _ in range(rng.randint(0, 10))
                    ],
                )
                for _ in range(200)
            ]
            # past dist_symmetric's 16-point gate, so the verifier runs its symmetric fill
            + [
                (
                    [
                        (rng.choice((-3, 0, 1, 4, 0.5, True)), rng.choice((-2, 0, 2, 3, 1.5)))
                        for _ in range(rng.randint(16, 20))
                    ],
                )
                for _ in range(2)
            ]
        ),
        lambda n, rng: [([(i, 2 * i) for i in range(n)],)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "knapsack": Spec(
        "knapsack",
        3,
        "best total value of items taken at most once under a weight capacity (weights >= 0)",
        oracle_knapsack,
        lambda: (
            (list(w), list(v), c)
            for k in range(4)
            for w in itertools.product((0, 1, 2), repeat=k)
            for v in itertools.product((-1, 1, 2), repeat=k)
            for c in range(4)
        ),
        knapsack_cases,
        lambda n, rng: [([1 + i % 7 for i in range(n)], [1 + i % 11 for i in range(n)], n)],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "binom_sum_incl": Spec(
        "binom_sum_incl",
        1,
        "sum of C(i, j) over 0 <= j <= i <= n, for integers n >= 0",
        oracle_binom_sum_incl,
        lambda: ((n,) for n in range(12)),
        lambda rng: [(rng.randint(0, 30),) for _ in range(200)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "binom_sum_excl": Spec(
        "binom_sum_excl",
        1,
        "sum of C(i, j) over 0 <= j <= i <= n - 1, for integers n >= 0",
        oracle_binom_sum_excl,
        lambda: ((n,) for n in range(12)),
        lambda rng: [(rng.randint(0, 30),) for _ in range(200)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "binom_sum_pos": Spec(
        "binom_sum_pos",
        1,
        "sum of C(i, j) over 1 <= j <= i <= n, for integers n >= 0",
        oracle_binom_sum_pos,
        lambda: ((n,) for n in range(12)),
        lambda rng: [(rng.randint(0, 30),) for _ in range(200)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "gcd": Spec(
        "gcd",
        2,
        "greatest common divisor of two integers >= 1",
        oracle_gcd,
        lambda: ((a, b) for a in range(1, 13) for b in range(1, 13)),
        lambda rng: [(rng.randint(1, 300), rng.randint(1, 300)) for _ in range(200)],
        lambda n, rng: [(n, 1), (n, n - 1)],  # subtraction takes n steps
        ProofDomain(nested=True),
        guarded=True,
    ),
    "mult": Spec(
        "mult",
        2,
        "product x * y of an integer x and an integer y >= 0, by repeated addition",
        oracle_mult,
        lambda: ((x, y) for x in range(-3, 6) for y in range(0, 8)),
        lambda rng: [(rng.randint(-50, 50), rng.randint(0, 60)) for _ in range(200)],
        lambda n, rng: [(3, n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "powmod": Spec(
        "powmod",
        3,
        "base^exponent mod modulus for exponent >= 0 and modulus >= 1",
        oracle_powmod,
        lambda: ((b, e, m) for b in range(-3, 6) for e in range(0, 7) for m in range(1, 8)),
        lambda rng: [
            (rng.randint(-40, 40), rng.randint(0, 80), rng.randint(1, 500)) for _ in range(200)
        ],
        lambda n, rng: [(3, n, 1000003)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "sub_mod": Spec(
        "sub_mod",
        2,
        "remainder of n divided by a, for a >= 1 and n >= 0 (arguments a, n)",
        oracle_sub_mod,
        lambda: ((a, n) for a in range(1, 9) for n in range(0, 20)),
        lambda rng: [(rng.randint(1, 40), rng.randint(0, 400)) for _ in range(200)],
        lambda n, rng: [(1, n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "sub_divmod": Spec(
        "sub_divmod",
        2,
        "(quotient, remainder) of n divided by d, for d >= 1 and n >= 0 (arguments d, n)",
        oracle_sub_divmod,
        lambda: ((d, n) for d in range(1, 9) for n in range(0, 20)),
        lambda rng: [(rng.randint(1, 40), rng.randint(0, 400)) for _ in range(200)],
        lambda n, rng: [(1, n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "legendre": Spec(
        "legendre",
        2,
        "0 if q divides p, 1 if p is a square modulo q, else -1 (the Legendre symbol for an odd prime q)",
        oracle_legendre,
        lambda: ((p, q) for p in range(-4, 31) for q in range(1, 31)),
        lambda rng: [(rng.randint(-500, 500), rng.randint(1, 400)) for _ in range(200)],
        lambda n, rng: [legendre_worst(n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "prime_factors": Spec(
        "prime_factors",
        1,
        "prime factors of n >= 2 in ascending order, with multiplicity",
        oracle_prime_factors,
        lambda: ((n,) for n in range(2, 80)),
        lambda rng: [(rng.randint(2, 3000),) for _ in range(150)],
        lambda n, rng: [(max(n, 2),)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "pow10": Spec(
        "pow10",
        2,
        "x * 10^(p - 1) for p >= 1, x for p <= 1: x with p - 1 zeros appended",
        oracle_pow10,
        lambda: ((x, p) for x in range(0, 12) for p in range(-1, 8)),
        lambda rng: [(rng.randint(0, 10**12), rng.randint(-2, 40)) for _ in range(200)],
        lambda n, rng: [(7, n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "tchoukaillon": Spec(
        "tchoukaillon",
        1,
        "OEIS A382454: solutions winning the Tchoukaillon game with n seeds and 2n pits; "
        "equivalently the Mahonian number M(2n+1, n), permutations of {1..2n+1} with n inversions",
        oracle_tchoukaillon,
        lambda: ((n,) for n in range(11)),  # 1, 2, 9, 49, 285, 1717, 10569, 66013, ...
        # cap at n = 30: the slow impl traces ~n^2.8 lines, and identify()
        # runs on opts.budget // 10; n = 60 would blow that budget before
        # the spec can confirm a match.
        lambda rng: [(rng.randint(0, 30),) for _ in range(60)],
        # n // 2 seeds: tchoukaillon_loop traces ~n^2.8 lines, n = 400 cost the demo 25 s
        lambda n, rng: [(n // 2,)],
        ProofDomain(with_int=True),
        timed=True,
    ),
    "a352881": Spec(
        "a352881",
        1,
        "k in [1, 10^n) maximizing the count of divisors d of k*k with max(1, k*k//(10^n-k)+1) <= d <= k",
        oracle_a352881,
        lambda: ((n,) for n in range(1, 4)),
        lambda rng: [(rng.randint(1, 3),) for _ in range(50)],
        lambda n, rng: [(rng.randint(1, 3),)],
        ProofDomain(with_int=True),
    ),
    "digit_multiply": Spec(
        "digit_multiply",
        3,
        "product of two digit arrays (least significant digit at index 0) in base 'base'",
        oracle_digit_multiply,
        lambda: (
            (a, b, base)
            for a in lists((0, 1), 0, 3)
            for b in lists((0, 1), 0, 3)
            for base in [2, 8, 10, 16]
        ),
        lambda rng: [
            (
                [rng.randint(0, min(2, base - 1)) for _ in range(rng.randint(0, 5))],
                [rng.randint(0, min(2, base - 1)) for _ in range(rng.randint(0, 5))],
                base,
            )
            for base in (rng.choice([2, 8, 10, 16]) for _ in range(200))
        ],
        lambda n, rng: [
            (a, b, base) for a in shapes(n, rng) for b in shapes(n, rng) for base in [10]
        ],
        ProofDomain(with_int=True, with_funcs=True),
        guarded=True,
    ),
    "trapping_rain_water": Spec(
        "trapping_rain_water",
        1,
        "water held between bars of heights >= 0: sum of min(left max, right max) - height",
        oracle_trapping_rain_water,
        lambda: ((h,) for h in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.randint(0, 20) for _ in range(rng.randint(0, 25))],) for _ in range(200)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(nonneg=True),
        guarded=True,
    ),
    "min_window": Spec(
        "min_window",
        2,
        "shortest window of s holding every character of t with multiplicity, leftmost on a tie",
        oracle_min_window,
        lambda: (
            ("".join(s), "".join(t))
            for n in range(7)
            for s in itertools.product("ab", repeat=n)
            for m in range(4)
            for t in itertools.product("ab", repeat=m)
        ),
        lambda rng: [
            (
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 25))),
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 4))),
            )
            for _ in range(300)
        ],
        # the answer is the whole text: every window of every width is checked
        lambda n, rng: [("ab" * (n // 2), "ab" * (n // 4) + "c"), ("a" * n, "a" * n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "product_except_self": Spec(
        "product_except_self",
        1,
        "per entry, the product of all the other entries",
        oracle_product_except_self,
        lambda: ((a,) for a in lists((-1, 0, 1, 2), 0, 5)),
        lambda rng: [
            ([rng.choice((-2, -1, 0, 1, 2, 3, True)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [
            ([1] * n,),
            ([0] + [1] * (n - 1),),
            ([1] * (n - 1) + [0],),
            ([1, -1] * (n // 2),),
        ],
        guarded=True,
    ),
    "candy": Spec(
        "candy",
        1,
        "fewest candies, one each at least, a child above a neighbour's rating gets more",
        oracle_candy,
        lambda: ((r,) for r in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [([rng.randint(0, 5) for _ in range(rng.randint(0, 25))],) for _ in range(200)],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "gas_station": Spec(
        "gas_station",
        2,
        "first station to start a full lap of a circuit with gas[i] in and cost[i] out, or -1",
        oracle_gas_station,
        lambda: (
            (list(g), list(c))
            for n in range(5)
            for g in itertools.product((0, 1, 2), repeat=n)
            for c in itertools.product((0, 1, 2), repeat=n)
        ),
        lambda rng: [
            (
                [rng.randint(0, 6) for _ in range(n)],
                [rng.randint(0, 5) for _ in range(n)],
            )
            for n in (rng.randint(0, 20) for _ in range(300))
        ],
        # every start but the last runs to the final station before the tank fails
        lambda n, rng: [([1] * (n - 1) + [0], [1] * n), ([1] * n, [1] * n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "rotate_array": Spec(
        "rotate_array",
        2,
        "the list rotated right by k places (left when k is negative), as a new list",
        oracle_rotate_array,
        lambda: ((a, k) for a in lists((0, 1, 2), 1, 5) for k in range(-6, 8)),
        lambda rng: [
            ([rng.randint(0, 9) for _ in range(n)], rng.randint(-40, 40))
            for n in (rng.randint(1, 25) for _ in range(300))
        ],
        lambda n, rng: [(s, n - 1) for s in shapes(n, rng)],
        ProofDomain(with_target=True),
    ),
    "merge_intervals": Spec(
        "merge_intervals",
        1,
        "closed [start, end] intervals fused where they share a point, ordered by start",
        oracle_merge_intervals,
        lambda: (
            ([list(x) for x in iv],)
            for n in range(4)
            for iv in itertools.product([(s, e) for s in range(4) for e in range(s, 4)], repeat=n)
        ),
        lambda rng: [
            (
                [
                    [start, start + rng.randint(0, 6)]
                    for start in (rng.randint(0, 20) for _ in range(rng.randint(0, 15)))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            ([[2 * i, 2 * i + 1] for i in range(n)],),
            ([[2 * i, 2 * i + 1] for i in range(n, 0, -1)],),
            ([[i, i + 1] for i in range(n)],),
        ],
        ProofDomain(nested=True),
    ),
    "jump_game": Spec(
        "jump_game",
        1,
        "can the last index be reached from index 0 with jumps of at most a[i] (a[i] >= 0)",
        oracle_jump_game,
        lambda: ((a,) for a in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [([rng.randint(0, 4) for _ in range(rng.randint(0, 25))],) for _ in range(300)],
        lambda n, rng: [([n] * n,), (list(range(n)),), ([1] * n,)],
        ProofDomain(nonneg=True),
        guarded=True,
    ),
    "longest_unique": Spec(
        "longest_unique",
        1,
        "length of the longest substring without a repeated character",
        oracle_longest_unique,
        lambda: (("".join(s),) for n in range(7) for s in itertools.product("abc", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abcd") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        # all characters distinct: no start ever stops early
        lambda n, rng: [("".join(chr(0x100 + i) for i in range(n)),), ("ab" * (n // 2),)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "container_water": Spec(
        "container_water",
        1,
        "largest min(h[i], h[j]) * (j - i) over bars i < j of heights >= 0",
        oracle_container_water,
        lambda: ((h,) for h in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.randint(0, 20) for _ in range(rng.randint(0, 25))],) for _ in range(200)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(nonneg=True),
        guarded=True,
    ),
    "power_swap_pairs": Spec(
        "power_swap_pairs",
        1,
        "number of pairs 1 <= x < y <= n with x ** y congruent to y ** x modulo n",
        oracle_power_swap_pairs,
        lambda: ((n,) for n in range(-2, 18)),
        lambda rng: [(rng.randint(0, 40),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "power_swap_ordered": Spec(
        "power_swap_ordered",
        1,
        "number of ordered pairs 1 <= x, y <= n with x ** y congruent to y ** x modulo n",
        oracle_power_swap_ordered,
        lambda: ((n,) for n in range(-2, 18)),
        lambda rng: [(rng.randint(0, 40),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "falling_path_sum": Spec(
        "falling_path_sum",
        1,
        "smallest falling-path sum: one cell per row, a column one step from the row above at most",
        oracle_falling_path_sum,
        # every grid up to 3 x 3 over a 2- or 3-value alphabet, all dimensions included
        lambda: (
            (g,)
            for rows, cols, alphabet in (
                (1, 1, (-1, 0, 2)),
                (1, 2, (-1, 0, 2)),
                (2, 1, (-1, 0, 2)),
                (2, 2, (-1, 0, 2)),
                (1, 3, (-1, 0, 2)),
                (3, 1, (-1, 0, 2)),
                (2, 3, (-1, 0, 2)),
                (3, 2, (-1, 0, 2)),
                (3, 3, (-1, 1)),
            )
            for g in rect_matrices(alphabet, rows, cols)
        ),
        lambda rng: [(random_rect_grid(rng),) for _ in range(300)],
        # n cells: a square grid (side isqrt(n)) is the awkward shape for both directions
        lambda n, rng: [
            (
                [
                    [
                        rng.randint(-9, 9) if rng.random() < 0.5 else (r + c) % 7 - 3
                        for c in range(max(1, math.isqrt(n)))
                    ]
                    for r in range(max(1, math.isqrt(n)))
                ],
            )
        ],
        ProofDomain(nested=True),
        timed=True,
    ),
    "z_array": Spec(
        "z_array",
        1,
        "for each position, the length of the longest prefix of the text matching there (0 at 0)",
        oracle_z_array,
        lambda: (("".join(t),) for n in range(8) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("".join(rng.choice("ab") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
    ),
    "prefix_function": Spec(
        "prefix_function",
        1,
        "for each prefix, the length of its longest proper border (pi[0] = 0)",
        oracle_prefix_function,
        lambda: (("".join(t),) for n in range(8) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("".join(rng.choice("ab") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
    ),
    "palindrome_radii": Spec(
        "palindrome_radii",
        1,
        "odd/even palindrome radii per centre (Manacher d1/d2, counts)",
        oracle_palindrome_radii,
        lambda: (("".join(t),) for n in range(8) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("".join(rng.choice("ab") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
    ),
    "lcs_length": Spec(
        "lcs_length",
        2,
        "length of the longest common subsequence of two texts",
        oracle_lcs_length,
        lambda: (
            ("".join(s), "".join(t))
            for n in range(4)
            for s in itertools.product("ab", repeat=n)
            for m in range(4)
            for t in itertools.product("ab", repeat=m)
        ),
        lambda rng: [
            (
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 20))),
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 20))),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n, "a" * n),
            ("ab" * (n // 2), "ba" * (n // 2)),
            (
                "".join(rng.choice("ab") for _ in range(n)),
                "".join(rng.choice("ab") for _ in range(n)),
            ),
        ],
        ProofDomain(nested=True),
    ),
    "distinct_substrings": Spec(
        "distinct_substrings",
        1,
        "number of distinct non-empty substrings of a text",
        oracle_distinct_substrings,
        lambda: (("".join(t),) for n in range(8) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("".join(rng.choice("ab") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
    ),
    "expectiminimax": Spec(
        "expectiminimax",
        1,
        "expectiminimax value of a game tree with chance nodes under optimal play (root maximises, levels alternate, chance nodes take the weighted average of their children by integer weights)",
        oracle_expectiminimax,
        lambda: ((t,) for t in _exp_trees(2, (0, 1))),
        # no bound on the leaves: a form that assumes one must fail
        lambda rng: [(_random_exp_tree(rng, 5, top),) for top in (3, 1000) for _ in range(300)],
        lambda n, rng: [(_worst_exp_tree(n, rng),)],
        ProofDomain(nested=True),
    ),
    "minimax": Spec(
        "minimax",
        1,
        "value of a game tree under optimal play (root maximises, levels alternate, leaves hold scores)",
        oracle_minimax,
        lambda: ((t,) for t in _game_trees(2, (-1, 0, 1, 2))),
        lambda rng: [(_random_game_tree(rng, 5),) for _ in range(300)],
        lambda n, rng: [(_ordered_game_tree(n, rng, True),)],
        ProofDomain(nested=True),
    ),
    "alpha_beta": Spec(
        "alpha_beta",
        3,
        "alpha-beta return value within [alpha, beta] (the game-tree value clamped to the window)",
        oracle_alpha_beta,
        _alpha_beta_cases,
        _random_alpha_beta_cases,
        lambda n, rng: [(_sorted_game_tree(n), -(10**9), 10**9)],
        ProofDomain(nested=True),
    ),
    "unique_intersection": Spec(
        "unique_intersection",
        2,
        "distinct items of a also in the list b, in order of first appearance in a, under list membership (`is` or ==)",
        oracle_unique_intersection,
        # 1 == True, a shared NaN object, a string and an unhashable list on either side
        lambda: (
            (a, b)
            for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 3)
            for b in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 2)
        ),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 8))
                ],
            )
            for _ in range(300)
        ],
        # every item of a is distinct and in b, at its end: every membership test scans all of b
        lambda n, rng: [(list(range(n)), list(range(n)))],
        ProofDomain(with_list=True),
        timed=True,
    ),
    "euler_quadratic_primes": Spec(
        "euler_quadratic_primes",
        1,
        "(k, a, b) for a, b in [-l, l) maximising the run of primes n^2 + a*n + b for n = 0..k-1 (first pair on ties)",
        oracle_euler_quadratic_primes,
        lambda: ((m,) for m in range(-2, 16)),
        lambda rng: [(rng.randint(0, 45),) for _ in range(120)],
        # l grows with the size; the pair loop is quadratic in l, so keep the timed sizes tractable
        lambda n, rng: [(n // 10 + 1,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "mulmod": Spec(
        "mulmod",
        3,
        "a * b mod m for an integer a, b >= 0 and m >= 1",
        oracle_mulmod,
        lambda: ((a, b, m) for a in range(-3, 6) for b in range(0, 8) for m in range(1, 8)),
        lambda rng: [
            (rng.randint(-40, 40), rng.randint(0, 80), rng.randint(1, 500)) for _ in range(200)
        ],
        lambda n, rng: [(3, n, 1000003)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "daily_temperatures": Spec(
        "daily_temperatures",
        1,
        "for each index, the number of steps to the next strictly greater value; 0 if none",
        oracle_daily_temperatures,
        lambda: ((a,) for a in lists((0, 1, 2), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 20))],) for _ in range(300)
        ],
        # a decreasing run never finds a greater value: the scan walks to the end every time
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "valid_parentheses": Spec(
        "valid_parentheses",
        1,
        "is a string over ()[]{} properly nested: every bracket closed by its own kind, in order",
        oracle_valid_parentheses,
        lambda: (("".join(s),) for n in range(6) for s in itertools.product("()[]{}", repeat=n)),
        lambda rng: [(_random_brackets(rng),) for _ in range(300)],
        # fully nested: every replace pass peels one layer; the scan repeats n / 2 times
        lambda n, rng: [("(" * (n // 2) + ")" * (n // 2),), ("[(" * (n // 4) + ")]" * (n // 4),)],
        ProofDomain(nested=True),
        timed=True,
    ),
    "first_missing_positive": Spec(
        "first_missing_positive",
        1,
        "smallest integer >= 1 that is not an item of the list",
        oracle_first_missing_positive,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, 3), 0, 5)),
        lambda rng: [
            ([rng.randint(-3, 12) for _ in range(rng.randint(0, 12))],) for _ in range(300)
        ],
        # 1..n: every membership test scans the list, and the answer is n + 1
        lambda n, rng: [(list(range(n, 0, -1)),), (list(range(1, n + 1)),)],
        ProofDomain(),
        timed=True,
        guarded=True,
    ),
    "move_zeroes": Spec(
        "move_zeroes",
        1,
        "the items that are not 0 in their order, then the items equal to 0 (0, False, 0.0)",
        oracle_move_zeroes,
        # 1 == True, 0 == False == 0.0 and a NaN that is nonzero
        lambda: ((a,) for a in lists((0, 1, 2, True, False, 0.0, NAN), 0, 4)),
        lambda rng: [
            ([rng.choice((0, 0, 1, 2, 3, False, 0.0, NAN)) for _ in range(rng.randint(0, 20))],)
            for _ in range(300)
        ],
        # zeros up front: each one is popped from the front of the list
        lambda n, rng: [([0] * (n // 2) + [1] * (n - n // 2),), ([0, 1] * (n // 2),)],
        ProofDomain(),
        timed=True,
        guarded=True,
    ),
    "min_subarray_len": Spec(
        "min_subarray_len",
        2,
        "length of the shortest non-empty run of a with sum >= t; 0 if no run reaches t (arguments a, t)",
        oracle_min_subarray_len,
        lambda: ((a, t) for a in lists((-1, 0, 1, 2, 3), 0, 5) for t in range(-1, 8)),
        lambda rng: [
            (
                [
                    rng.randint(-1, 9) if rng.random() < 0.1 else rng.randint(0, 9)
                    for _ in range(rng.randint(0, 14))
                ],
                rng.randint(-1, 40),
            )
            for _ in range(300)
        ],
        # the target is out of reach: every start sums to the end of the list
        lambda n, rng: [([1] * n, n + 1), ([1] * n, n)],
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "first_unique": Spec(
        "first_unique",
        1,
        "index of the first item that occurs exactly once in the list (equality); -1 if none",
        oracle_first_unique,
        # 1 == True, a NaN object (equal to nothing but itself) and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 5)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, 3, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 14))
                ],
            )
            for _ in range(300)
        ],
        # every item repeated, the lone one last: each count scans the whole list
        lambda n, rng: [(list(range(n // 2)) * 2 + [n],), ([0] * n,)],
        ProofDomain(),
        timed=True,
        guarded=True,
    ),
    "fibonacci": Spec(
        "fibonacci",
        1,
        "fibonacci numbers F(n) for integers n >= 0, F(0) = 0, F(1) = 1",
        oracle_fibonacci,
        lambda: ((n,) for n in range(20)),
        # small n: naive-recursive surface forms are verified against these cases
        lambda rng: [(rng.randint(0, 22),) for _ in range(300)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "min_coins": Spec(
        "min_coins",
        2,
        "fewest coins (unlimited supply) summing to amount; -1 if impossible"
        " (denominations >= 1, amount >= 0)",
        oracle_min_coins,
        lambda: (
            (list(coins), amount)
            for k in range(5)
            for coins in itertools.combinations((1, 2, 3, 4), k)
            for amount in range(10)
        ),
        min_coins_cases,
        # coins [1, n//2] keep the try-all recursion quadratic (measurable);
        # denser coin sets make it exponential and unmeasurable at demo sizes
        lambda n, rng: [([1, max(1, n // 2)], n)],
        ProofDomain(nested=True),
    ),
    "activity_selection": Spec(
        "activity_selection",
        1,
        "maximum number of pairwise non-overlapping activities [start, finish);"
        " touching is allowed",
        oracle_activity_selection,
        lambda: (
            ([list(a) for a in subset],)
            for k in range(5)
            for subset in itertools.combinations(
                ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)), k
            )
        ),
        activity_selection_cases,
        # every activity starts at 0: the include/skip recursion pays a linear
        # skip chain per taken activity, O(n^2); denser shapes are exponential
        lambda n, rng: [([[0, k + 1] for k in range(n)],)],
        ProofDomain(nested=True),
    ),
    "missing_number": Spec(
        "missing_number",
        1,
        "the one value of 0..len(a) absent from a (a holds each other value once)",
        oracle_missing_number,
        lambda: (
            (list(p),)
            for n in range(4)
            for missing in range(n + 1)
            for p in itertools.permutations([x for x in range(n + 1) if x != missing])
        ),
        missing_number_cases,
        # missing value last: every candidate pays a growing `in` scan, O(n^2)
        # on the clock (the scan runs in C, hence timed=True)
        lambda n, rng: [(list(range(n)),)],
        ProofDomain(),
        timed=True,
        # a random missing value, guarded vs scan: 5.3 vs 5.1 us at 64, 7.9 vs 10.5 at 96
        min_len=MISSING_NUMBER_MIN,
    ),
    "binary_search": Spec(
        "binary_search",
        2,
        "first index of t in the sorted (non-decreasing) list a, or -1 if absent",
        oracle_binary_search,
        lambda: (
            (list(a), t)
            for n in range(5)
            for a in itertools.combinations_with_replacement((0, 1, 2), n)
            for t in (-1, 0, 1, 2, 3)
        ),
        binary_search_cases,
        # target past the end: the linear scan pays for every element, O(n);
        # the binary search still takes O(log n) steps
        lambda n, rng: [(list(range(n)), n)],
        # sortedness is a precondition the prover domains cannot express
        ProofDomain(nested=True),
    ),
    "max_non_adjacent_sum": Spec(
        "max_non_adjacent_sum",
        1,
        "maximum sum over subsets with no two adjacent (empty subset allowed)",
        oracle_max_non_adjacent_sum,
        lambda: ((list(a),) for n in range(6) for a in itertools.product((-1, 1, 2), repeat=n)),
        max_non_adjacent_sum_cases,
        # growing values: the endings scan pays an inner scan per position,
        # O(n^2); the pair sweep stays linear on the same shape
        lambda n, rng: [(list(range(n)),)],
        ProofDomain(),
    ),
    "word_break": Spec(
        "word_break",
        2,
        "whether s segments into one or more dictionary words (reuse allowed; words are non-empty)",
        oracle_word_break,
        lambda: (
            (s, list(words))
            for n in range(5)
            for s in ("".join(p) for p in itertools.product("ab", repeat=n))
            for k in range(4)
            for words in itertools.combinations(("a", "b", "aa", "ab", "ba", "bb"), k)
        ),
        word_break_cases,
        # words "a" and "a" * (n//2) on "a" * n: the try-all recursion (no
        # early exit) pays ~n^2/4 nodes, compositions of 1s and n//2s; the
        # reachable DP stays linear
        lambda n, rng: [("a" * n, ["a", "a" * max(1, n // 2)])],
        ProofDomain(nested=True),
    ),
    "subset_sum": Spec(
        "subset_sum",
        2,
        "whether some subset of arr sums to required_sum (elements and required_sum >= 0; empty subset sums to 0)",
        oracle_is_sum_subset,
        lambda: (
            (list(a), t)
            for n in range(5)
            for a in itertools.product((1, 2, 5, 6), repeat=n)
            for t in range(13)
        ),
        subset_sum_cases,
        # every element 2, target 3 (unreachable): the try-all recursion pays
        # ~n^2/2 calls (each position walks the rest at remaining 1); the DP
        # stays linear because the target is fixed
        lambda n, rng: [([2] * n, 3)],
        ProofDomain(nested=True, with_target=True),
    ),
    "is_isomorphic": Spec(
        "is_isomorphic",
        2,
        "whether s and t have the same pattern of equalities (s[i] == s[j] iff t[i] == t[j])",
        oracle_is_isomorphic,
        lambda: (
            (s, t)
            for n in range(5)
            for s in ("".join(p) for p in itertools.product("ab", repeat=n))
            for m in range(5)
            for t in ("".join(p) for p in itertools.product("ab", repeat=m))
        ),
        is_isomorphic_cases,
        # all characters distinct on both sides: the pairwise scan checks
        # every pair, O(n^2); the two dicts stay linear
        lambda n, rng: [
            (
                "".join(chr(0x100 + i) for i in range(n)),
                "".join(chr(0x300 + i) for i in range(n)),
            )
        ],
        ProofDomain(nested=True),
    ),
    "h_index": Spec(
        "h_index",
        1,
        "largest h such that at least h papers have >= h citations (citations >= 0)",
        oracle_h_index,
        lambda: ((a,) for a in lists((0, 1, 2, 3), 0, 5)),
        h_index_cases,
        # every citation = n: each candidate h scans all n papers, O(n^2);
        # sort + scan stays linear on the same shape
        lambda n, rng: [([n] * n,)],
        ProofDomain(nonneg=True),
        timed=True,
    ),
    "optimal_merge_cost": Spec(
        "optimal_merge_cost",
        1,
        "least total cost of merging all files pairwise (a merge costs the sum of the two sizes; sizes >= 0)",
        oracle_optimal_merge_cost,
        lambda: ((a,) for a in lists((0, 1, 2, 3), 0, 5)),
        optimal_merge_cost_cases,
        # all sizes 1: each of the n-1 merges rescans the whole list for the
        # two minima, O(n^2); the heap stays linear on the same shape
        lambda n, rng: [([1] * n,)],
        ProofDomain(nonneg=True),
    ),
    "is_prime": Spec(
        "is_prime",
        1,
        "whether n is prime (exactly two divisors, 1 and itself; n >= 0)",
        oracle_is_prime,
        lambda: ((n,) for n in range(60)),
        is_prime_cases,
        is_prime_worst,
        ProofDomain(with_int=True),
    ),
    "mode": Spec(
        "mode",
        1,
        "sorted distinct values with maximal frequency (empty list gives [])",
        oracle_mode,
        lambda: ((a,) for a in lists((0, 1, 2), 0, 6)),
        mode_cases,
        # all distinct: every a.count(x) scans the whole list, O(n^2) on the
        # clock (the scan runs in C, hence timed=True); Counter stays linear
        lambda n, rng: [(list(range(n)),)],
        ProofDomain(),
        timed=True,
    ),
    "search_sorted_matrix": Spec(
        "search_sorted_matrix",
        2,
        "0-based (row, col) of t in a matrix with non-decreasing rows and columns (distinct entries), or (-1, -1) if absent",
        oracle_search_sorted_matrix,
        search_sorted_matrix_exhaustive,
        search_sorted_matrix_cases,
        search_sorted_matrix_worst,
        ProofDomain(nested=True),
    ),
    "josephus": Spec(
        "josephus",
        2,
        "last person standing in a circle of n people when every k-th is eliminated, counting from person 1 (n >= 1, k >= 1)",
        oracle_josephus,
        lambda: ((n, k) for n in range(1, 11) for k in range(1, 7)),
        josephus_cases,
        # k = 1: every pop takes the front element, shifting the whole list
        # in C each time, O(n^2) on the clock (hence timed=True)
        lambda n, rng: [(n, 1)],
        # an (n, k) int pair has no prover domain (with_int only fills one int)
        ProofDomain(nested=True),
        timed=True,
    ),
    "sudoku": Spec(
        "sudoku",
        1,
        "completed grid of a uniquely-solvable Sudoku puzzle (0 = empty; None if the givens conflict or no completion exists)",
        oracle_sudoku,
        sudoku_exhaustive,
        sudoku_cases,
        sudoku_worst,
        ProofDomain(nested=True),
    ),
    "remove_digit": Spec(
        "remove_digit",
        1,
        "largest number obtainable by deleting one digit of |n| (|n| >= 10)",
        oracle_remove_digit,
        lambda: ((n,) for n in range(-199, 200) if abs(n) >= 10),
        remove_digit_cases,
        remove_digit_worst,
        ProofDomain(with_int=True),
        timed=True,
    ),
    "largest_divisible_chain_length": Spec(
        "largest_divisible_chain_length",
        1,
        "length of the longest subset whose elements pairwise divide or are divided (positive ints)",
        oracle_largest_divisible_chain_length,
        largest_divisible_chain_exhaustive,
        largest_divisible_chain_cases,
        largest_divisible_chain_worst,
    ),
    "minimum_cost_path": Spec(
        "minimum_cost_path",
        1,
        "cheapest right/down path sum from top-left to bottom-right of a non-empty integer matrix (endpoints counted)",
        oracle_minimum_cost_path,
        minimum_cost_path_exhaustive,
        minimum_cost_path_cases,
        minimum_cost_path_worst,
        ProofDomain(nested=True),
    ),
    "osa_distance": Spec(
        "osa_distance",
        2,
        "optimal string alignment distance of a and b (Levenshtein plus adjacent transposition at cost 1)",
        oracle_osa_distance,
        osa_distance_exhaustive,
        osa_distance_cases,
        osa_distance_worst,
        ProofDomain(nested=True),
    ),
    "min_palindrome_cuts": Spec(
        "min_palindrome_cuts",
        1,
        "minimum cuts partitioning the string into palindromes (empty string needs none)",
        oracle_min_palindrome_cuts,
        min_palindrome_cuts_exhaustive,
        min_palindrome_cuts_cases,
        min_palindrome_cuts_worst,
        ProofDomain(nested=True),
    ),
    "partition_count": Spec(
        "partition_count",
        1,
        "number of partitions of n into positive parts, order irrelevant (n >= 0)",
        oracle_partition_count,
        partition_count_exhaustive,
        partition_count_cases,
        partition_count_worst,
        ProofDomain(with_int=True),
    ),
    "longest_palindromic_subsequence_length": Spec(
        "longest_palindromic_subsequence_length",
        1,
        "length of the longest palindromic subsequence of the string (empty string gives 0)",
        oracle_longest_palindromic_subsequence_length,
        longest_palindromic_subsequence_length_exhaustive,
        longest_palindromic_subsequence_length_cases,
        longest_palindromic_subsequence_length_worst,
        ProofDomain(nested=True),
    ),
    "integer_period": Spec(
        "integer_period",
        1,
        "smallest period p < n of a sequence (xs[j] == xs[j + p] everywhere, partial last cycle allowed), else None",
        oracle_integer_period,
        lambda: itertools.chain(
            ((list(t),) for n in range(9) for t in itertools.product((0, 1), repeat=n)),
            ((list(t),) for n in range(6) for t in itertools.product((0, 1, 2), repeat=n)),
        ),
        lambda rng: (
            [
                (
                    (lambda base, reps, cut: (base * reps)[: len(base) * reps - cut])(
                        [rng.randint(0, 3) for _ in range(rng.randint(1, 5))],
                        rng.randint(1, 6),
                        rng.randint(0, 2),
                    ),
                )
                for _ in range(200)
            ]
            + [([rng.randint(0, 2) for _ in range(rng.randint(0, 20))],) for _ in range(100)]
        ),
        # a long run of equal items ending in a different one: every candidate period scans far before failing
        lambda n, rng: [
            ([0] * (n - 1) + [1],),
            ([0, 1] * (n // 2),),
            ([rng.randint(0, 1) for _ in range(n)],),
        ],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "discrete_log": Spec(
        "discrete_log",
        3,
        "smallest x in [0, p) with g^x mod p == h, None if none (p >= 2)",
        oracle_discrete_log,
        lambda: ((g, h, p) for p in range(2, 12) for g in range(-2, 13) for h in range(-1, 13)),
        discrete_log_cases,
        discrete_log_worst,
        ProofDomain(nested=True),
        guarded=True,
    ),
    "remove_all": Spec(
        "remove_all",
        2,
        "the items of a that are not x (list equality), in order (arguments a, x)",
        oracle_remove_all,
        # 1 == True, a shared NaN object (equal only to itself) and an unhashable item
        lambda: ((a, x) for a in lists((0, 1, True, NAN), 0, 4) for x in (0, 1, NAN, UNHASHABLE)),
        remove_all_cases,
        remove_all_worst,
        ProofDomain(with_target=True),
        timed=True,
    ),
    "first_positions": Spec(
        "first_positions",
        2,
        "for each query, the index of its first occurrence in a (list equality); -1 if absent",
        oracle_first_positions,
        lambda: ((a, q) for a in lists((0, 1, True), 0, 3) for q in lists((0, 1, 2, NAN), 0, 2)),
        first_positions_cases,
        first_positions_worst,
        ProofDomain(with_list=True),
        timed=True,
        guarded=True,
    ),
    "partition_labels": Spec(
        "partition_labels",
        1,
        "sizes of the most pieces the string splits into with no character in two pieces",
        oracle_partition_labels,
        lambda: (("".join(s),) for n in range(7) for s in itertools.product("abc", repeat=n)),
        partition_labels_cases,
        partition_labels_worst,
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "pivot_index": Spec(
        "pivot_index",
        1,
        "smallest index whose left items sum to its right items; -1 if none",
        oracle_pivot_index,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        long_int_cases,
        # no pivot: both slice sums run in full at every index
        lambda n, rng: [([1] * n,), (list(range(1, n + 1)),)],
        ProofDomain(),
        timed=True,
        guarded=True,
    ),
    "subarray_min_sum": Spec(
        "subarray_min_sum",
        1,
        "sum of the minimum of every non-empty contiguous run",
        oracle_subarray_min_sum,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        long_int_cases,
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(),
        guarded=True,
    ),
    "max_width_ramp": Spec(
        "max_width_ramp",
        1,
        "largest j - i with i <= j and a[i] <= a[j]; 0 for the empty list",
        oracle_max_width_ramp,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        long_int_cases,
        max_width_ramp_worst,
        ProofDomain(),
        guarded=True,
    ),
    "distinct_in_windows": Spec(
        "distinct_in_windows",
        2,
        "number of distinct items in each length-k window (arguments a, k >= 1, hashable items)",
        oracle_distinct_in_windows,
        lambda: ((a, k) for a in lists((0, 1, True, NAN), 0, 4) for k in range(1, len(a) + 2)),
        distinct_in_windows_cases,
        # half-length windows: each set copies n / 2 items
        lambda n, rng: [(list(range(n)), n // 2), ([0, 1] * (n // 2), n // 2)],
        ProofDomain(with_k=True),
        timed=True,
    ),
    "anagram_starts": Spec(
        "anagram_starts",
        2,
        "start indices of the windows of s that are anagrams of p (arguments s, p)",
        oracle_anagram_starts,
        lambda: (
            ("".join(s), "".join(p))
            for n in range(6)
            for s in itertools.product("ab", repeat=n)
            for m in range(4)
            for p in itertools.product("ab", repeat=m)
        ),
        anagram_starts_cases,
        # pattern n/2 long in a text 3n/2 long: n + 1 windows, each sorted in full; at n = 50
        # the replacement already passes its cutoffs (16 pattern chars, 32 windows)
        lambda n, rng: [
            ("a" * (n + n // 2), "a" * (n // 2)),
            ("ab" * (3 * n // 4), "ba" * (n // 4)),
        ],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "group_anagrams": Spec(
        "group_anagrams",
        1,
        "words with the same letter counts grouped, groups by first appearance, words in order",
        oracle_group_anagrams,
        lambda: ((w,) for w in lists(("", "a", "ab", "ba", "aab", "aba"), 0, 4)),
        group_anagrams_cases,
        # every word its own group: each word is compared with every earlier group
        lambda n, rng: [([chr(CJK_BASE + i) for i in range(n)],)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "kth_largest": Spec(
        "kth_largest",
        2,
        "the k-th largest item, duplicates counted (arguments a, 1 <= k <= len(a))",
        oracle_kth_largest,
        lambda: ((a, k) for a in lists((-1, 0, 1, True, 0.5), 1, 4) for k in range(1, len(a) + 1)),
        kth_largest_cases,
        # the median: k - 1 = n / 2 rounds of max + remove over the whole list
        lambda n, rng: [(list(range(n)), n // 2), ([1] * n, n // 2)],
        ProofDomain(with_k=True),
        timed=True,
        guarded=True,
    ),
    "subarray_sums_total": Spec(
        "subarray_sums_total",
        1,
        "sum of the sums of every non-empty contiguous run",
        oracle_subarray_sums_total,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        long_int_cases,
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(),
        guarded=True,
    ),
    "odd_sum_subarrays": Spec(
        "odd_sum_subarrays",
        1,
        "number of non-empty contiguous runs with an odd sum",
        oracle_odd_sum_subarrays,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        long_int_cases,
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(),
        guarded=True,
    ),
    "multiples_sum": Spec(
        "multiples_sum",
        1,
        "sum of the integers k in [0, n) divisible by 3 or 5 (0 for n <= 0)",
        oracle_multiples_sum,
        lambda: ((n,) for n in range(-3, 61)),
        lambda rng: [(rng.randint(0, 3000),) for _ in range(200)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "figurate_intersection": Spec(
        "figurate_intersection",
        1,
        "the numbers <= n that are triangular, pentagonal and hexagonal, ascending",
        oracle_figurate_intersection,
        lambda: ((n,) for n in range(-2, 200)),
        lambda rng: [(rng.randint(0, 60000),) for _ in range(100)],
        # list membership is C work: scale the value so the n-sized scans dominate the clock
        lambda n, rng: [(n * FIGURATE_SCALE,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "streak_count": Spec(
        "streak_count",
        2,
        "how many n with 1 < n < N have streak(n) == s, streak(n) the largest k with i + 1"
        " dividing n + i for every i < k (s >= 1)",
        oracle_streak_count,
        lambda: ((s, n_max) for s in range(1, 6) for n_max in range(0, 50)),
        lambda rng: [(rng.randint(1, 8), rng.randint(0, 3000)) for _ in range(100)],
        lambda n, rng: [(2, n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "eulercoin_sum": Spec(
        "eulercoin_sum",
        2,
        "sum of the terms k * inc mod m, k = 1..m-1, smaller than every earlier term"
        " (m >= 2, gcd(inc, m) == 1)",
        oracle_eulercoin_sum,
        lambda: (
            (inc, mod)
            for mod in range(2, 30)
            for inc in range(-mod, 2 * mod)
            if math.gcd(inc, mod) == 1
        ),
        eulercoin_cases,
        # inc = m - 1 makes every term a coin: m - 1, m - 2, ..., 1
        lambda n, rng: [(n - 1, n)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "prime_pair_connection": Spec(
        "prime_pair_connection",
        2,
        "smallest x * 10^d + p1 (x >= 0, d the digit count of p1) divisible by p2"
        " (p1 >= 1, p2 >= 1 coprime to 10)",
        oracle_prime_pair_connection,
        lambda: ((p1, p2) for p1 in range(1, 25) for p2 in coprime_to_ten(40)),
        lambda rng: [(rng.randint(1, 3000), rng.choice(coprime_to_ten(3000))) for _ in range(150)],
        # p2 = 10j + 9 and p1 = 1: x = p2 - j - 1, about 0.9 p2 steps
        lambda n, rng: [(1, 10 * (n // 10) + 9)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "totient": Spec(
        "totient",
        1,
        # defined for n >= 1; 0 is probed too (phi(0) = 0), see the oracle
        "Euler's phi: how many k in 1..n have gcd(k, n) == 1 (n >= 1)",
        oracle_totient,
        lambda: ((n,) for n in range(0, 121)),
        lambda rng: [(rng.randint(1, 5000),) for _ in range(150)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "binom_prime_factor_sum": Spec(
        "binom_prime_factor_sum",
        2,
        "sum of the prime factors of C(n, r), with multiplicity (0 <= r <= n)",
        oracle_binom_prime_factor_sum,
        lambda: ((n, r) for n in range(0, 31) for r in range(0, n + 1)),
        lambda rng: (
            [(n, rng.randint(0, n)) for n in (rng.randint(0, 300) for _ in range(150))]
            # min(r, n - r) >= 64 and min(r, n - r) * n >= 2^16: the Legendre form's gate
            + [(n, rng.randint(64, n - 64)) for n in (rng.randint(1024, 1100) for _ in range(2))]
        ),
        # the central coefficient: a prime factor near n, so the trial division walks to n
        # dividing a number of about n bits
        lambda n, rng: [(n, n // 2)],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "totient_chain_lengths": Spec(
        "totient_chain_lengths",
        1,
        "for n = 0..L, the number of terms in n, phi(n), phi(phi(n)), ..., 1 (0 for n = 0)",
        oracle_totient_chain_lengths,
        lambda: ((limit,) for limit in range(0, 31)),
        lambda rng: [(rng.randint(0, 150),) for _ in range(40)],
        # the walk costs about L^2 / 2 gcd lines per call: a quarter of the size keeps it measurable
        lambda n, rng: [(n // 4,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "reciprocal_pair_count": Spec(
        "reciprocal_pair_count",
        1,
        # defined for n >= 1; negatives are probed too (the oracle gives 0)
        "how many pairs 1 <= x <= y have 1/x + 1/y = 1/n (n >= 1)",
        oracle_reciprocal_pair_count,
        lambda: ((n,) for n in range(-2, 121)),
        lambda rng: [(rng.randint(1, 5000),) for _ in range(150)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "divisor_power_summatory": Spec(
        "divisor_power_summatory",
        3,
        "sum over i = 1..n of sigma_k(i), the sum of d^k over the divisors d of i, mod M"
        " (n >= 0, k >= 0, M >= 1)",
        oracle_divisor_power_summatory,
        lambda: ((n, k, m) for n in range(0, 25) for k in range(0, 5) for m in (1, 2, 7, 1000)),
        divisor_power_cases,
        lambda n, rng: [(n, 2, 10**9 + 7)],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "floor_div_sum": Spec(
        "floor_div_sum",
        1,
        "the number of divisors of 1, 2, ..., n summed, which is the sum of n // j for j = 1..n",
        oracle_floor_div_sum,
        lambda: ((n,) for n in range(-2, 81)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(60)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "block_fill_count": Spec(
        "block_fill_count",
        1,
        "ways to fill a row of n cells with blocks at least 3 long, any two separated by an"
        " empty cell (n >= 0)",
        oracle_block_fill_count,
        lambda: ((n,) for n in range(0, 40)),
        lambda rng: [(rng.randint(0, 600),) for _ in range(60)],
        # sum(ways[: i - 3]) is one line per step: the clock sees the quadratic slices
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        timed=True,
        guarded=True,
    ),
    "aliquot_sums_upto": Spec(
        "aliquot_sums_upto",
        1,
        "for k = 0..n, the sum of the divisors of k below k (0 for k = 0)",
        oracle_aliquot_sums_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "divisor_counts_upto": Spec(
        "divisor_counts_upto",
        1,
        "for k = 0..n, the number of divisors of k (0 for k = 0)",
        oracle_divisor_counts_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "divisor_square_sums_upto": Spec(
        "divisor_square_sums_upto",
        1,
        "for k = 0..n, the squares of the divisors of k summed (0 for k = 0)",
        oracle_divisor_square_sums_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "totients_upto": Spec(
        "totients_upto",
        1,
        "for k = 0..n, Euler's phi(k): how many j in 1..k have gcd(j, k) == 1 (0 for k = 0)",
        oracle_totients_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "mobius_upto": Spec(
        "mobius_upto",
        1,
        "for k = 0..n, the Moebius function: 0 if a square > 1 divides k, else (-1)^(number of"
        " prime factors) (0 for k = 0)",
        oracle_mobius_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "smallest_factor_upto": Spec(
        "smallest_factor_upto",
        1,
        "for k = 0..n, the smallest prime factor of k (k itself for k < 2)",
        oracle_smallest_factor_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "radicals_upto": Spec(
        "radicals_upto",
        1,
        "for k = 0..n, the product of the distinct primes dividing k (0 for k = 0, 1 for k = 1)",
        oracle_radicals_upto,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 200),) for _ in range(30)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "first_n_primes": Spec(
        "first_n_primes",
        1,
        "the first n primes in ascending order (n <= 0 gives [])",
        oracle_first_n_primes,
        lambda: ((n,) for n in range(-2, 61)),
        lambda rng: [(rng.randint(0, 300),) for _ in range(40)],
        lambda n, rng: [(n,)],
        # the trip count of `while len(primes) < n` depends on the primes found: symbolic
        # execution on an int n never bounds it, so --prove reports unsupported up front
        ProofDomain(nested=True),
        guarded=True,
    ),
    "smallest_prime_factor_sum": Spec(
        "smallest_prime_factor_sum",
        1,
        "the smallest prime factors of 2..n summed (0 for n < 2)",
        oracle_smallest_prime_factor_sum,
        lambda: ((n,) for n in range(-2, 81)),
        lambda rng: [(rng.randint(0, 600),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "squarefree_count": Spec(
        "squarefree_count",
        1,
        "how many k in 1..n are squarefree (no square d^2 > 1 divides k)",
        oracle_squarefree_count,
        lambda: ((n,) for n in range(-2, 121)),
        # the trial loop runs about n^1.5 lines: 1500 stays inside the identify budget
        lambda rng: [(rng.randint(0, 1500),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "semiprime_count": Spec(
        "semiprime_count",
        1,
        "how many k in 1..n are a product of exactly two primes, not necessarily distinct",
        oracle_semiprime_count,
        lambda: ((n,) for n in range(-2, 121)),
        # the factoring loop runs about n^2 / log n lines: 800 stays inside the identify budget
        lambda rng: [(rng.randint(0, 800),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "smooth_count": Spec(
        "smooth_count",
        2,
        "how many k in 1..L have every prime factor <= B (1 included)",
        oracle_smooth_count,
        lambda: ((limit, bound) for limit in range(-1, 41) for bound in range(0, 13)),
        # the per-k division loop runs about L * B lines: kept inside the identify budget
        lambda rng: [(rng.randint(0, 1500), rng.randint(0, 50)) for _ in range(40)],
        # B = L // 4: the slow form divides by every d <= B for every k, O(L^2); most k are
        # B-smooth, so the walk is O(L) too, and the slope shows the gap
        lambda n, rng: [(n, n // 4)],
        # two integer arguments: integer lists cannot reach them, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "cube_full_divisor_count": Spec(
        "cube_full_divisor_count",
        1,
        "S(N): the cube-full divisors (every prime at least cubed, 1 included) of every k in"
        " 1..N, counted",
        oracle_cube_full_divisor_count,
        lambda: ((n,) for n in range(-2, 81)),
        # the divisor scan runs about N^2 lines: 300 stays inside the identify budget
        lambda rng: [(rng.randint(0, 300),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "eight_divisor_count": Spec(
        "eight_divisor_count",
        1,
        "how many k in 1..N have exactly eight divisors",
        oracle_eight_divisor_count,
        lambda: ((n,) for n in range(-2, 141)),
        # the divisor scan runs about N^2 lines: 400 stays inside the identify budget
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "gcd_pair_sum": Spec(
        "gcd_pair_sum",
        1,
        "gcd(i, j) summed over 1 <= i <= j <= N",
        oracle_gcd_pair_sum,
        lambda: ((n,) for n in range(-2, 41)),
        # the pair scan runs about N^2 lines: 400 stays inside the identify budget
        lambda rng: [(rng.randint(0, 400),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "coprime_pair_count": Spec(
        "coprime_pair_count",
        1,
        "how many pairs 1 <= i < j <= n have gcd(i, j) = 1",
        oracle_coprime_pair_count,
        lambda: ((n,) for n in range(-2, 31)),
        # the pair scan runs about 1.3 n^2 lines: 350 stays inside the identify budget
        lambda rng: [(rng.randint(0, 350),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "range_lcm_sum": Spec(
        "range_lcm_sum",
        1,
        "lcm(s1, ..., s2) summed over 1 <= s1 <= s2 <= N",
        oracle_range_lcm_sum,
        lambda: ((n,) for n in range(-2, 31)),
        # the run scan runs about N^3 / 3 lines: 60 stays inside the identify budget
        lambda rng: [(rng.randint(0, 60),) for _ in range(40)],
        # half-size N: the cubic reference stays inside the line budget at the measured sizes
        lambda n, rng: [(n // 2,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "sum_two_squares": Spec(
        "sum_two_squares",
        1,
        "how many pairs 0 <= a <= b have a^2 + b^2 = N",
        oracle_sum_two_squares,
        lambda: ((n,) for n in range(-2, 201)),
        # the pair scan runs about 3 N lines: 20000 stays inside the identify budget
        lambda rng: [(rng.randint(0, 20000),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "right_triangle_count": Spec(
        "right_triangle_count",
        1,
        "how many integer right triangles a < b < c have perimeter p",
        oracle_right_triangle_count,
        # the triple scan runs about p^3 / 3 lines: 70 stays inside the identify budget
        lambda: ((p,) for p in range(-2, 61)),
        lambda rng: [(rng.randint(0, 70),) for _ in range(40)],
        # half-size p: the cubic reference stays inside the line budget at the measured sizes
        lambda n, rng: [(n // 2,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "max_window_product": Spec(
        "max_window_product",
        2,
        "largest product of k consecutive items (items >= 0, k >= 1; 0 with no window)",
        oracle_max_window_product,
        lambda: ((a, k) for a in lists((0, 1, 2, 3), 0, 6) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in ([rng.randint(0, 9) for _ in range(rng.randint(0, 40))] for _ in range(300))
        ],
        # nonzero digits, half-length windows: the rescan multiplies n / 2 items per window
        lambda n, rng: [([rng.randint(1, 9) for _ in range(n)], max(1, n // 2))],
        ProofDomain(with_k=True),
        guarded=True,
    ),
    "power_of_two_with_prefix": Spec(
        "power_of_two_with_prefix",
        3,
        "the n-th j < limit whose 2^j starts with the digits of L, -1 if fewer than n",
        oracle_power_of_two_with_prefix,
        lambda: (
            (prefix, n, limit)
            for prefix in range(-1, 31)
            for n in range(0, 4)
            for limit in (-1, 0, 1, 5, 60)
        ),
        lambda rng: [
            (rng.randint(1, 300), rng.randint(1, 4), rng.randint(0, 3000)) for _ in range(40)
        ],
        # prefix 1 matches about 30% of j: n // 4 matches take j to about 0.8 n
        lambda n, rng: [(1, max(1, n // 4), 4 * n)],
        ProofDomain(nested=True),
        # str(2^j) costs O(j) inside a C builtin: the line count misses it
        timed=True,
        guarded=True,
    ),
    "tree_eval": Spec(
        "tree_eval",
        2,
        "value of the root of a full binary tree in heap order: leaves (a power of two of them) and one k x k table per internal node, a node being tables[i][left][right]",
        oracle_tree_eval,
        tree_eval_exhaustive,
        tree_eval_cases,
        # n leaves (a power of two), every node xor: re-checking both children before using
        # them calls each child twice per node, 4^h = n^2 calls; one bottom-up pass is linear
        tree_eval_worst,
        ProofDomain(nested=True),
    ),
    "clean_interpolation_sum": Spec(
        "clean_interpolation_sum",
        4,
        "p(x) mod P for the coefficient list p (constant term first, fewer than P of them) and an odd prime P, however the junk value tau is chosen",
        oracle_clean_interpolation_sum,
        clean_interpolation_exhaustive,
        clean_interpolation_cases,
        # degree n - 1 over a prime just above n: P - 1 evaluations of an n-term polynomial
        # (n^2 steps) against one Horner pass
        clean_interpolation_worst,
        ProofDomain(nested=True),
    ),
    "three_sum": Spec(
        "three_sum",
        1,
        "every value triple x <= y <= z from three distinct positions with "
        "x + y + z == 0, each distinct value triple once",
        oracle_three_sum,
        # lengths 0..4: 781 cases, enough for every count-guard shape; the
        # random 300 carry the longer lists, and identify() stays fast for the
        # arity-1 walk of unidentified functions
        lambda: ((a,) for a in lists((-2, -1, 0, 1, 2), 0, 4)),
        lambda rng: [
            ([rng.randint(-6, 6) for _ in range(rng.randint(0, 12))],) for _ in range(300)
        ],
        # distinct positive values: no triple sums to 0, so the sort + two-pointer
        # scan walks every pair and the triple loop walks all triples
        three_sum_worst,
        ProofDomain(nonneg=True),
    ),
    "rod_cutting": Spec(
        "rod_cutting",
        2,
        "best revenue of a rod of length n cut into pieces, each piece k sold "
        "at prices[k - 1] (the empty rod sells for 0)",
        oracle_rod_cutting,
        lambda: (
            (list(p), n)
            for length in range(5)
            for p in itertools.product((1, 2, 3, 4), repeat=length)
            for n in range(length + 1)
        ),
        rod_cutting_cases,
        # prices that grow with the piece length: the retry recursion is
        # exponential in n, so the growth shape halves it (as the cubic
        # references do), the DP is quadratic
        rod_cutting_worst,
        ProofDomain(nested=True),
    ),
    "min_rotation": Spec(
        "min_rotation",
        1,
        "index of the lexicographically smallest rotation of a string, the smallest index on a tie",
        oracle_min_rotation,
        lambda: (("".join(t),) for n in range(9) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        # one repeated letter: every rotation ties, so each comparison reads the whole string
        lambda n, rng: [("a" * n,), ("a" * (n - 1) + "b",)],
        ProofDomain(nested=True),
        timed=True,
    ),
    "weighted_interval_scheduling": Spec(
        "weighted_interval_scheduling",
        1,
        "largest total profit of pairwise non-overlapping jobs [start, finish, profit);"
        " touching is allowed",
        oracle_weighted_interval_scheduling,
        lambda: (
            ([list(j) for j in subset],)
            for k in range(4)
            for subset in itertools.combinations(
                (
                    (0, 1, 1),
                    (0, 2, 5),
                    (1, 2, 3),
                    (0, 3, 2),
                    (1, 3, 4),
                    (2, 3, 1),
                ),
                k,
            )
        ),
        weighted_interval_scheduling_cases,
        # every job starts at 0: the include/skip recursion pays a linear skip chain per
        # taken job, O(n^2); denser shapes are exponential
        lambda n, rng: [([[0, k + 1, k + 1] for k in range(n)],)],
        ProofDomain(nested=True),
    ),
    "max_square_remainder": Spec(
        "max_square_remainder",
        1,
        "largest remainder of (a-1)^n + (a+1)^n mod a^2 over n >= 1 (a >= 3)",
        oracle_max_square_remainder,
        # the pow scan runs about a^2 steps per a: 60 stays inside the identify budget
        lambda: ((a,) for a in range(3, 61)),
        lambda rng: [(rng.randint(3, 70),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "triple_with_sum": Spec(
        "triple_with_sum",
        1,
        "the lexicographically smallest integer right triangle a < b < c with perimeter n,"
        " none if none exists",
        oracle_triple_with_sum,
        # the pair scan runs about n^2 / 2 lines: 60 stays inside the identify budget
        lambda: ((n,) for n in range(-3, 61)),
        lambda rng: [(rng.randint(-20, 70),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "abundant_sum_free": Spec(
        "abundant_sum_free",
        1,
        "how many k in 1..l are not the sum of two abundant numbers (Euler 23)",
        oracle_abundant_sum_free,
        # the divisor scan plus the pair marking runs about l^2 / 2 lines: 60 stays
        # inside the identify budget
        lambda: ((L,) for L in range(-3, 61)),
        lambda rng: [(rng.randint(-10, 70),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "balanced_mobius_ranges": Spec(
        "balanced_mobius_ranges",
        1,
        "the balance of every interval [a, b] with 2 <= a <= b <= n, summed: the numbers"
        " with mu = +1 minus those with mu = -1 (Euler 464)",
        oracle_balanced_mobius_ranges,
        # the rescan runs about n^3 / 6 lines: 42 stays inside the identify budget
        lambda: ((n,) for n in range(-2, 43)),
        lambda rng: [(rng.randint(2, 50),) for _ in range(40)],
        # half-size n: the cubic reference stays inside the line budget at the measured sizes
        lambda n, rng: [(n // 2,)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "longest_prime_run_sum": Spec(
        "longest_prime_run_sum",
        2,
        "the sum of the first longest run of consecutive items (items >= 0) with a prime"
        " total <= L, none if no run qualifies (Euler 50)",
        oracle_longest_prime_run_sum,
        lambda: ((a, L) for a in lists((0, 1, 2, 3), 0, 4) for L in range(0, 13)),
        lambda rng: [
            (a, rng.randint(0, 30))
            for a in ([rng.randint(0, 9) for _ in range(rng.randint(0, 12))] for _ in range(300))
        ],
        # runs of ones up to n / 64: the slice sums hide in C, so the clock pays n^3
        lambda n, rng: [([1] * n, n // 64)],
        ProofDomain(with_target=True),
        timed=True,
        guarded=True,
    ),
    "mtf": Spec(
        "mtf",
        1,
        "move-to-front encoding of bytes: each byte's rank in the recency order, then it moves to the front",
        oracle_mtf,
        # every byte list over a 2-value alphabet up to 6 long, the extremes covered
        lambda: ((bytes(a),) for a in lists((0, 255), 0, 6)),
        # few distinct values, so ranks stay small and repeats exercise the move
        lambda rng: [
            (bytes(rng.choice((0, 1, 2, 3, 7, 128, 255)) for _ in range(rng.randint(0, 40))),)
            for _ in range(300)
        ],
        # a cycle through every value: ranks climb to 255 and the alphabet churns
        lambda n, rng: [
            (bytes(range(MTF_ALPHABET)) * (n // MTF_ALPHABET + 1),),
            (bytes(rng.randrange(MTF_ALPHABET) for _ in range(n)),),
        ],
        # the prover's integer list maps to bytes by val % 256: ranks are index()
        # walks the prover cannot follow (mtf_index's index raises ValueError
        # where the scan's counter raises IndexError), so --prove honestly
        # reports unsupported at a real length, never a vacuous proof
        ProofDomain(),
    ),
    "unmtf": Spec(
        "unmtf",
        1,
        "inverse move-to-front decoding: each index selects from the recency order, which moves to the front",
        oracle_unmtf,
        # indices below the alphabet size: every list over {0, 1} up to 6 long
        lambda: ((bytes(a),) for a in lists((0, 1), 0, 6)),
        # small indices keep the walk exact; a repeat moves the selected byte to the front
        lambda rng: [
            (bytes(rng.randrange(4) for _ in range(rng.randint(0, 40))),) for _ in range(300)
        ],
        # index 0 every time: the alphabet never moves, every pop is at the front
        lambda n, rng: [
            (bytes([0]) * n,),
            (bytes(rng.randrange(MTF_ALPHABET) for _ in range(n)),),
        ],
    ),
    "suffix_array": Spec(
        "suffix_array",
        1,
        "start indices of the suffixes of s in lexicographic order (a shorter suffix that is"
        " a prefix of a longer one comes first)",
        oracle_suffix_array,
        lambda: (("".join(t),) for n in range(9) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        # all-equal strings: the insertion walk compares every pair up to the end
        lambda n, rng: [("a" * n,), ("ab" * (n // 2),)],
        ProofDomain(nested=True),
    ),
    "wildcard_match": Spec(
        "wildcard_match",
        2,
        "whether p matches all of s, with ? standing for one character and * for any"
        " run including the empty one",
        oracle_wildcard_match,
        lambda: (
            ("".join(s), "".join(p))
            for n in range(5)
            for s in itertools.product("ab", repeat=n)
            for m in range(4)
            for p in itertools.product("ab*?", repeat=m)
        ),
        lambda rng: [
            (
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 20))),
                "".join(rng.choice("abc*?") for _ in range(rng.randint(0, 20))),
            )
            for _ in range(300)
        ],
        # one star mid-pattern and many stars: the table pays every cell, the
        # two-pointer one step per character
        lambda n, rng: [
            ("a" * n, "a" * (n // 2) + "*" + "a" * (n // 2)),
            ("a" * n, "*a" * (n // 2)),
        ],
        ProofDomain(nested=True),
    ),
    "longest_common_substring": Spec(
        "longest_common_substring",
        2,
        "the longest string occurring in both a and b, the lexicographically smallest on"
        " ties, empty if none",
        oracle_longest_common_substring,
        lambda: (
            ("".join(a), "".join(b))
            for n in range(5)
            for a in itertools.product("ab", repeat=n)
            for m in range(5)
            for b in itertools.product("ab", repeat=m)
        ),
        lambda rng: [
            (
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 20))),
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 20))),
            )
            for _ in range(300)
        ],
        # all-equal pairs: every table cell extends the run
        lambda n, rng: [("a" * n, "a" * n), ("ab" * (n // 2), "ba" * (n // 2))],
        ProofDomain(nested=True),
    ),
    "longest_repeating_substring": Spec(
        "longest_repeating_substring",
        1,
        "the longest substring of s occurring at least twice (occurrences may overlap), the"
        " lexicographically smallest on ties, empty if none",
        oracle_longest_repeating_substring,
        lambda: (("".join(t),) for n in range(9) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        # all-equal strings: every substring repeats, the scan hashes them all
        lambda n, rng: [("a" * n,), ("ab" * (n // 2),)],
        ProofDomain(nested=True),
    ),
    "burrows_wheeler_transform": Spec(
        "burrows_wheeler_transform",
        1,
        "the last column of the rotation matrix of s: the rotations sorted, ties (periodic s)"
        " by rotation start index",
        oracle_burrows_wheeler_transform,
        lambda: (("".join(t),) for n in range(9) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        # periodic strings: every rotation of a class walks past the whole of
        # each greater class, only its own equals stop the walk
        lambda n, rng: [("ab" * (n // 2),), ("aab" * (n // 3),)],
        ProofDomain(nested=True),
    ),
    "inverse_burrows_wheeler_transform": Spec(
        "inverse_burrows_wheeler_transform",
        1,
        "the smallest rotation of the string whose BWT is t (the inverse of"
        " burrows_wheeler_transform, canonical up to rotation)",
        oracle_inverse_bwt,
        # only forward images: an arbitrary t may have no inverse
        lambda: (
            (oracle_burrows_wheeler_transform("".join(s)),)
            for n in range(9)
            for s in itertools.product("ab", repeat=n)
        ),
        lambda rng: [
            (
                oracle_burrows_wheeler_transform(
                    "".join(rng.choice("abc") for _ in range(rng.randint(0, 30)))
                ),
            )
            for _ in range(300)
        ],
        # periodic strings: the preimages are rotations and the canonical choice matters
        lambda n, rng: [
            (oracle_burrows_wheeler_transform("ab" * (n // 2)),),
            (oracle_burrows_wheeler_transform("aab" * (n // 3)),),
        ],
        ProofDomain(nested=True),
    ),
    "run_length_encode": Spec(
        "run_length_encode",
        1,
        "[[count, value], ...] runs of equal adjacent values",
        oracle_run_length_encode,
        lambda: ((a,) for a in lists((0, 1), 0, 8)),
        lambda rng: [([rng.randint(0, 2) for _ in range(rng.randint(0, 30))],) for _ in range(300)],
        # one long run: a per-position recount walks it once per position
        lambda n, rng: [([0] * n,), ([0] * (n // 2) + [1] * (n - n // 2),)],
    ),
    "lcp_array": Spec(
        "lcp_array",
        1,
        "lengths of the longest common prefixes of adjacent suffix-array neighbours of s",
        oracle_lcp_array,
        lambda: (("".join(t),) for n in range(9) for t in itertools.product("ab", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("abc") for _ in range(rng.randint(0, 30))),) for _ in range(300)
        ],
        # all-equal strings: every adjacent pair expands to the shorter suffix's length
        lambda n, rng: [("a" * n,), ("ab" * (n // 2),)],
        ProofDomain(nested=True),
    ),
    "multi_pattern_search": Spec(
        "multi_pattern_search",
        2,
        "every occurrence of every distinct non-empty pattern of words in s, as (start,"
        " pattern) pairs sorted by start then pattern",
        oracle_multi_pattern_search,
        # every text over {a, b} up to 3 long, every word list up to 2 long over
        # the same alphabet with repeats (a repeat is one pattern)
        lambda: (
            (s, list(words))
            for n in range(4)
            for s in ("".join(t) for t in itertools.product("ab", repeat=n))
            for k in range(3)
            for words in itertools.product(("a", "b", "aa", "ab"), repeat=k)
        ),
        lambda rng: [
            (
                "".join(rng.choice("abc") for _ in range(rng.randint(0, 24))),
                [
                    "".join(rng.choice("abc") for _ in range(rng.randint(1, 3)))
                    for _ in range(rng.randint(0, 5))
                ],
            )
            for _ in range(300)
        ],
        # n distinct single characters absent from an all-a text: the per-pattern
        # scan pays positions x patterns, the automaton one trie plus one pass
        lambda n, rng: [
            ("a" * n, [chr(0x400 + j) for j in range(n)]),
            ("ab" * (n // 2), [chr(0x400 + j) + "c" for j in range(n // 2)]),
        ],
        ProofDomain(nested=True),
    ),
    "median_pairwise_product": Spec(
        "median_pairwise_product",
        1,
        "the median of all n^2 ordered-pair products a[i] * a[j] (i = j included, both"
        " orders; items >= 0, the list non-empty), the upper middle when n^2 is even",
        oracle_median_pairwise_product,
        lambda: ((list(a),) for n in range(1, 5) for a in itertools.product((0, 1, 2), repeat=n)),
        lambda rng: [([rng.randint(0, 9) for _ in range(rng.randint(1, 12))],) for _ in range(300)],
        # a small value range: the binary search runs a handful of rounds, each
        # one sweep of the two pointers; the all-pairs form still pays n^2
        lambda n, rng: [([0, 1, 2] * (n // 3 + 1),)],
        ProofDomain(nonneg=True),
    ),
    "hybrid_integer_count": Spec(
        "hybrid_integer_count",
        1,
        "the number of p^q * q^p <= n over primes p < q (Euler 800's C(n): C(800) = 2)",
        oracle_hybrid_integer_count,
        # every bound up to 120 plus the exact hybrid boundaries and the float
        # traps around them (3^13 * 13^3 is where an unguarded float log errs)
        lambda: (
            (n,)
            for n in [
                *range(2, 121),
                6271,
                6272,
                6273,
                30374,
                30375,
                30376,
                247807,
                247808,
                247809,
                3502727630,
                3502727631,
                3502727632,
                451508436991,
                451508436992,
                451508436993,
            ]
        ),
        lambda rng: [
            (
                rng.choice(
                    (
                        rng.randint(2, 10**7),
                        (lambda pq: pq[0] ** pq[1] * pq[1] ** pq[0] + rng.randint(-2, 2))(
                            sorted(rng.sample((2, 3, 5, 7, 11, 13), 2))
                        ),
                    )
                ),
            )
            for _ in range(300)
        ],
        # a power-of-two bound: the reference's double loop and trial divisions
        # pay ~n^2.5 lines, the sieve plus two pointers ~n
        lambda n, rng: [(1 << n,)],
        ProofDomain(with_int=True),
    ),
    "assignment_max": Spec(
        "assignment_max",
        1,
        "the largest total of one entry per row of grid, all in distinct columns"
        " (a rectangular matrix with at most as many rows as columns; 0 when empty)",
        oracle_assignment_max,
        # every matrix up to 3x3 with rows <= columns: three values for the
        # small shapes, two for the 2x3 and 3x3 blocks (three everywhere
        # would make 20k cases)
        lambda: (
            ([list(row) for row in rows],)
            for m in range(4)
            for k in range(m, 4)
            for alphabet in ((0, 1, 2) if m * k <= 4 else (0, 1),)
            for rows in itertools.product(itertools.product(alphabet, repeat=k), repeat=m)
        ),
        lambda rng: [
            ([[rng.randint(0, 9) for _ in range(m + w)] for _ in range(m)],)
            for m, w in ((rng.randint(1, 4), rng.randint(0, 2)) for _ in range(300))
        ],
        # a fixed 12-column matrix widened from 2 rows at n = 50 to 5 rows at
        # n = 200: the permutation tree pays P(12, rows) nodes, the DP one pass
        # over the 4096 column subsets
        lambda n, rng: [
            ([[(r * 7 + c * 3) % 10 for c in range(12)] for r in range(min(5, 1 + n // 50))],)
        ],
        ProofDomain(nested=True),
    ),
    "clean_product_roots": Spec(
        "clean_product_roots",
        3,
        "prod(xs) mod P for two value lists of equal length < P - 1 and an odd prime P,"
        " recovered as minus the sum over the P - 1 powers of a primitive root w of"
        " prod_i(w^j * tau_i + x_i), whatever the junk values taus are (Lemma 7 of the"
        " Cook-Mertz tree-evaluation algorithm)",
        oracle_clean_product_roots,
        clean_product_exhaustive,
        clean_product_cases,
        # t = n factors over a prime just above n + 1: P - 1 products of n terms
        # (n^2 steps) against one running product
        clean_product_worst,
        ProofDomain(nested=True),
    ),
    "weighted_sums": Spec(
        "weighted_sums",
        2,
        "sum of weights[i] * values[i] over every prefix 0..i",
        oracle_weighted_sums,
        # equal-length pairs: a shorter values list makes the oracle raise
        lambda: (
            (w, v)
            for n in range(4)
            for w in lists((-1, 1, 0.1, 1e16), n, n)
            for v in lists((-1, 1, 0.1, 1e16), n, n)
        ),
        weighted_sums_cases,
        # the rescan pays ~n^2/2 products whatever the data; the running pass ~n
        lambda n, rng: [(s, s) for s in shapes(n, rng)],
        ProofDomain(with_list=True),
        guarded=True,
    ),
    "weighted_window_sum": Spec(
        "weighted_window_sum",
        2,
        "sum of (j + 1) * a[i + j] over every window of size k (k >= 1)",
        oracle_weighted_window_sum,
        lambda: ((a, k) for a in lists((-1, 1, 0.1, 1e16), 0, 5) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in (
                [
                    rng.choice((-10, -1, 0, 3, True, 0.1, 0.7, 1e16))
                    for _ in range(rng.randint(0, 30))
                ]
                for _ in range(300)
            )
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
        guarded=True,
    ),
    "difference_array": Spec(
        "difference_array",
        2,
        "array after range increments [l, r) += v on a zero list of length n",
        oracle_difference_array,
        # n up to 4, up to 2 updates with l <= r <= n and v in {-1, 1}
        lambda: (
            (n, [list(u) for u in ups])
            for n in range(5)
            for ups in lists(
                tuple((lo, hi, v) for lo in range(5) for hi in range(lo, 5) for v in (-1, 1)), 0, 2
            )
            if all(hi <= n for _lo, hi, _v in ups)
        ),
        difference_array_cases,
        # updates of the full range, one per element: every position is touched n times
        lambda n, rng: [
            (n, [[0, n, 1]] * n),
            (n, [[i, n, 1] for i in range(n)]),
            (n, [[rng.randint(0, n), n, rng.randint(-3, 3)] for _ in range(n)]),
        ],
        guarded=True,
    ),
    "k_way_merge": Spec(
        "k_way_merge",
        1,
        "merge k sorted lists into one sorted list",
        oracle_k_way_merge,
        # every list of up to 3 sorted rows over a small alphabet
        lambda: (
            ([list(row) for row in rows],)
            for rows in lists(((0,), (1,), (0, 1), (1, 0), (0, 0), ()), 0, 3)
            if all(list(row) == sorted(row) for row in rows)
        ),
        k_way_merge_cases,
        # k = n rows of one element: the head scan compares every row per output
        lambda n, rng: [
            ([[i] for i in range(n)],),
            ([list(range(n))],),
            ([[i % 3] * 3 for i in range(max(1, n // 3))],),
            ([sorted(rng.randint(-5, 5) for _ in range(4)) for _ in range(max(1, n // 4))],),
        ],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "sum_over_subsets": Spec(
        "sum_over_subsets",
        1,
        "for every mask, the sum of the entries at its submasks (the subset-sum transform)",
        oracle_sum_over_subsets,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 5)),
        sum_over_subsets_cases,
        # one full list: every bit is processed over every mask
        lambda n, rng: [
            (list(range(n)),),
            ([1] * n,),
            ([rng.randint(-5, 5) for _ in range(n)],),
        ],
        guarded=True,
    ),
    "max_points_on_line": Spec(
        "max_points_on_line",
        1,
        "largest number of points (x, y) on one line; 0 for no points",
        oracle_max_points_on_line,
        # every list of up to 4 points of a 3 x 3 grid, duplicates included
        lambda: (
            (pts,) for pts in lists(tuple((x, y) for x in range(3) for y in (-1, 0, 1)), 0, 4)
        ),
        max_points_on_line_cases,
        # one line, a grid (many lines), duplicates on a line, general position;
        # n // 2 points: maxpts_triples is cubic, and n = 400 cost the demo 30 s
        lambda n, rng: [
            ([(i, i) for i in range(n // 2)],),
            ([(i % 5, i // 5) for i in range(n // 2)],),
            ([(0, 0)] * (n // 4) + [(i, i) for i in range(n // 2 - n // 4)],),
            ([(rng.randint(-n, n), rng.randint(-n, n)) for _ in range(n // 2)],),
        ],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "coin_change_ways": Spec(
        "coin_change_ways",
        2,
        "number of combinations of coins (unlimited) summing to amount",
        oracle_coin_change_ways,
        # positive denominations, small amounts
        lambda: ((list(coins), amount) for coins in lists((1, 2, 3), 0, 3) for amount in range(9)),
        coin_change_ways_cases,
        # many coins and a large amount: every (coin, amount) cell is visited
        lambda n, rng: [
            ([1], n),
            (list(range(1, max(2, n // 2))), n),
            (sorted(rng.randint(1, 50) for _ in range(max(1, n // 4))), n),
        ],
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "stock_k_transactions": Spec(
        "stock_k_transactions",
        2,
        "best profit with at most k buy-then-sell rounds, one share at a time",
        oracle_stock_k_transactions,
        lambda: ((list(p), k) for p in lists((-1, 0, 1), 0, 6) for k in range(4)),
        stock_k_transactions_cases,
        # k on the size: the table scans every past day per (day, transaction)
        lambda n, rng: [
            ([i % 2 for i in range(n)], max(1, n // 8)),
            (list(range(n)), max(1, n // 8)),
            ([rng.randint(0, 50) for _ in range(n)], max(1, n // 8)),
        ],
        ProofDomain(with_k=True),
        guarded=True,
    ),
    "min_jumps": Spec(
        "min_jumps",
        1,
        "fewest jumps from 0 to the last index (a[i] = farthest jump from i), -1 if unreachable",
        oracle_min_jumps,
        lambda: ((list(a),) for a in lists((0, 1, 2), 0, 6)),
        lambda rng: [([rng.randint(0, 3) for _ in range(rng.randint(0, 12))],) for _ in range(300)],
        # forced single steps, one big jump, uniform reach, random
        lambda n, rng: [
            ([1] * n,),
            ([n] + [0] * n,),
            ([2] * n,),
            ([rng.randint(0, 3) for _ in range(n)],),
        ],
        ProofDomain(nonneg=True),
    ),
    "longest_common_prefix": Spec(
        "longest_common_prefix",
        1,
        'the longest prefix shared by every word ("" for no words)',
        oracle_longest_common_prefix,
        lambda: (([*ws],) for ws in lists(("ab", "a", "ba", ""), 0, 3)),
        longest_common_prefix_cases,
        # a long first word cut by every other: the rescan walks k down n times
        lambda n, rng: [
            (["x" * n] + ["x"] * n,),
            (["x" * n, "x" * (n // 2)],),
            (["".join(rng.choice("ab") for _ in range(4)) for _ in range(n)],),
        ],
        ProofDomain(nested=True),
    ),
    "count_palindromic_substrings": Spec(
        "count_palindromic_substrings",
        1,
        "number of palindromic substrings, occurrences counted",
        oracle_count_palindromic_substrings,
        lambda: (("".join(t),) for t in lists(("a", "b"), 0, 6)),
        count_palindromic_substrings_cases,
        # one long run: every centre expands the whole way
        lambda n, rng: [
            ("a" * n,),
            ("ab" * (n // 2),),
            ("".join(rng.choice("abc") for _ in range(n)),),
        ],
        ProofDomain(nested=True),
    ),
    "topological_order": Spec(
        "topological_order",
        1,
        "lexicographically smallest topological order of a DAG, [] if cyclic",
        oracle_topological_order,
        # every directed graph (self-loops included) on n <= 3 nodes
        lambda: (
            ([sorted(e) for e in edges],)
            for n in range(4)
            for edges in itertools.product(
                [list(c) for r in range(n + 1) for c in itertools.combinations(range(n), r)],
                repeat=n,
            )
        ),
        topological_order_cases,
        # a chain, a star, a complete DAG, random sparse edges
        lambda n, rng: [
            ([[i + 1] for i in range(n - 1)] + [[]] if n else [],),
            ([[]] + [[0] for _ in range(n - 1)] if n else [],),
            # a reverse chain: the only ready node sits at the end every round
            ([[]] + [[i - 1] for i in range(1, n)] if n else [],),
            ([sorted(rng.sample(range(n), min(n, 3))) for _ in range(n)],),
        ],
        ProofDomain(nested=True),
    ),
    "decode_string": Spec(
        "decode_string",
        1,
        "decode k[encoded] groups, nested, multi-digit k",
        oracle_decode_string,
        lambda: (("".join([x]),) for x in encoded_strings(2)),
        decode_string_cases,
        # deep nesting, many groups, one big repeat
        lambda n, rng: [
            ("a" * n,),
            ("2[a]" * (n // 4),),
            ("1[" * (n // 2) + "a" + "]" * (n // 2),),
            (f"{max(1, n)}[a]",),
        ],
        ProofDomain(nested=True),
    ),
    "max_xor_subset": Spec(
        "max_xor_subset",
        1,
        "largest xor of a subset of a (0 for the empty subset)",
        oracle_max_xor_subset,
        lambda: ((list(a),) for a in lists((0, 1, 2, 3), 0, 5)),
        max_xor_subset_cases,
        # one bit per element, then everything on the top bit
        lambda n, rng: [
            ([1 << (i % 30) for i in range(n)],),
            ([1 << 30] * n,),
            ([rng.randint(0, 1 << 20) for _ in range(n)],),
        ],
        guarded=True,
    ),
    "median_two_sorted": Spec(
        "median_two_sorted",
        2,
        "lower median of two sorted lists, None when both are empty",
        oracle_median_two_sorted,
        lambda: (
            (list(a), list(b))
            for a in sorted_lists((-1, 0, 1), 0, 4)
            for b in sorted_lists((-1, 0, 1), 0, 4)
        ),
        lambda rng: [
            (
                sorted(rng.choice((-5, 0, 1, 3, True)) for _ in range(rng.randint(0, 10))),
                sorted(rng.choice((-5, 0, 1, 3, True)) for _ in range(rng.randint(0, 10))),
            )
            for _ in range(300)
        ],
        # both lists long, one long one empty, all equal
        lambda n, rng: [
            (list(range(n)), list(range(n, 2 * n))),
            ([], list(range(n))),
            ([3] * n, [3] * n),
            ([rng.randint(-9, 9) for _ in range(n)], [rng.randint(-9, 9) for _ in range(n)]),
        ],
        ProofDomain(with_list=True),
        guarded=True,
    ),
    "dijkstra": Spec(
        "dijkstra",
        1,
        "shortest distances from node 0 in a non-negative weighted graph, -1 if unreachable",
        oracle_dijkstra,
        # every directed weighted graph on n <= 2 nodes: each edge list is any
        # list of up to 2 (neighbour, weight) pairs
        lambda: (
            ([list(e) for e in edges],)
            for n in range(3)
            for edges in itertools.product(
                lists(tuple((v, w) for v in range(n) for w in range(3)), 0, 2), repeat=n
            )
        ),
        dijkstra_cases,
        # a chain, a star, dense edges, a long path after a wide fan
        lambda n, rng: [
            ([[[i + 1, 1]] for i in range(n - 1)] + [[]] if n else [],),
            ([[[i, i % 7 + 1] for i in range(1, n)]] + [[] for _ in range(n - 1)] if n else [],),
            ([[[j, (i + j) % 9] for j in range(min(n, 20))] for i in range(n)],),
            ([[[i, 100] for i in range(1, n)]] + [[[i, 1]] for i in range(n)] if n else [],),
        ],
        ProofDomain(nested=True),
    ),
    "spiral_diagonal_sum": Spec(
        "spiral_diagonal_sum",
        1,
        "sum of both diagonals of the n x n number spiral, the centre counted once (n <= 0 is 0)",
        oracle_spiral_diagonal_sum,
        lambda: ((n,) for n in range(0, 9)),
        spiral_diagonal_sum_cases,
        # odd sizes, a quarter of n: the matrix is (n/2 + 1)^2 cells, quadratic in n
        lambda n, rng: [(2 * (n // 4) + 1,)],
        ProofDomain(with_int=True),
    ),
    "proper_divisors": Spec(
        "proper_divisors",
        1,
        "divisors of n below n, ascending (n <= 1 has none)",
        oracle_proper_divisors,
        lambda: ((n,) for n in range(-3, 30)),
        proper_divisors_cases,
        # a prime: the scan runs to n and finds only 1
        lambda n, rng: [(max(2, n),)],
        ProofDomain(with_int=True),
    ),
    "multiplicative_order": Spec(
        "multiplicative_order",
        2,
        "smallest k >= 1 with a^k == 1 (mod n), None when gcd(a, n) != 1 or n < 1 (n = 1 is order 1)",
        oracle_multiplicative_order,
        lambda: ((a, n) for a in range(-3, 7) for n in range(0, 13)),
        multiplicative_order_cases,
        # a = 2 against odd n: the order is a large fraction of n
        lambda n, rng: [(2, max(3, n | 1))],
        # two integer arguments: integer lists cannot reach them, --prove reports unsupported
        ProofDomain(nested=True),
    ),
    "count_smaller_after": Spec(
        "count_smaller_after",
        1,
        "for each item, how many later items are strictly smaller",
        oracle_count_smaller_after,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        lambda rng: [
            ([rng.randint(-5, 5) for _ in range(rng.randint(0, 20))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,
    ),
    "running_median": Spec(
        "running_median",
        1,
        "median of every prefix (mean of the two middle items for even lengths)",
        oracle_running_median,
        lambda: ((a,) for a in lists((-1, 0, 1, 2, True), 0, 5)),
        lambda rng: [
            ([rng.randint(-5, 5) for _ in range(rng.randint(0, 20))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        # sorted() of each prefix runs in C: one line, O(n log n) time per step
        timed=True,
        guarded=True,
    ),
    "range_sum_queries": Spec(
        "range_sum_queries",
        2,
        "sum(a[l:r]) for each (l, r) query, Python slice rules included",
        oracle_range_sum_queries,
        lambda: itertools.chain(
            (
                (a, [(lo, hi)])
                for a in lists((-1, 0, 2), 0, 3)
                for lo in range(-4, 5)
                for hi in range(-4, 5)
            ),
            # an int subclass whose + is off by one, and enough queries that the
            # prefix table is chosen (work > 2n): an isinstance guard sums wrongly
            [([1, OffsetInt(1)], [(0, 2)] * 3)],
        ),
        range_sum_queries_cases,
        # n queries over the whole list: n slice sums of n items each
        lambda n, rng: [(s, [(i % 3, n) for i in range(n)]) for s in shapes(n, rng)],
        # a list of query tuples: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "maximal_rectangle": Spec(
        "maximal_rectangle",
        1,
        "area of the largest all-ones (== 1) axis-aligned rectangle in a grid",
        oracle_maximal_rectangle,
        maximal_rectangle_exhaustive,
        maximal_rectangle_cases,
        # 2 x n and n x 2 grids of ones: ~n^2 rectangles, ~n cells
        lambda n, rng: [([[1] * n, [1] * n],), ([[1, 1] for _ in range(n)],)],
        ProofDomain(nested=True),
    ),
    "subarray_xor_k": Spec(
        "subarray_xor_k",
        2,
        "number of non-empty contiguous runs whose XOR is k",
        oracle_subarray_xor_k,
        lambda: ((a, k) for a in lists((0, 1, 2, 3), 0, 4) for k in range(-1, 5)),
        lambda rng: [
            (a, rng.randint(0, 7))
            for a in ([rng.randint(0, 7) for _ in range(rng.randint(0, 20))] for _ in range(300))
        ],
        lambda n, rng: [(s, 0) for s in shapes(n, rng)],
        ProofDomain(with_target=True),
        guarded=True,
    ),
    "longest_valid_parentheses": Spec(
        "longest_valid_parentheses",
        1,
        "length of the longest balanced substring of '(' and ')'",
        oracle_longest_valid_parentheses,
        lambda: (("".join(t),) for n in range(8) for t in itertools.product("()x", repeat=n)),
        lambda rng: [
            ("".join(rng.choice("(()))x") for _ in range(rng.randint(0, 24))),) for _ in range(300)
        ],
        # every start scans to the end: all opens, and balanced pairs
        lambda n, rng: [("(" * n,), ("()" * (n // 2),)],
        ProofDomain(nested=True),
    ),
    "celebrity": Spec(
        "celebrity",
        1,
        "the person everybody else knows who knows nobody else, or -1",
        oracle_celebrity,
        celebrity_exhaustive,
        celebrity_cases,
        celebrity_worst,
        ProofDomain(nested=True),
    ),
    "four_sum_count": Spec(
        "four_sum_count",
        4,
        "number of index tuples (i, j, k, l) with a[i] + b[j] + c[k] + d[l] == 0",
        oracle_four_sum_count,
        lambda: itertools.chain(
            (
                (a, b, c, d)
                for a in lists((-1, 0, 1), 0, 2)
                for b in lists((-1, 1), 0, 2)
                for c in lists((0, 1), 0, 2)
                for d in lists((-1, 0), 0, 1)
            ),
            # an int subclass whose + is off by one: an isinstance guard sums wrongly
            [([OffsetInt(1)], [-1], [-1], [-2])],
        ),
        four_sum_count_cases,
        four_sum_count_worst,
        # four lists: integer lists cannot reach them, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "auc": Spec(
        "auc",
        2,
        "ROC AUC of scores against 0/1 labels: P(positive above negative) + half the ties, None without both classes",
        oracle_auc,
        # scores and labels of the same length: ties, a shared NaN, mixed types
        lambda: (
            (s, list(y))
            for s in lists((0, 1, NAN), 0, 4)
            for y in itertools.product((0, 1), repeat=len(s))
        ),
        auc_cases,
        # balanced classes with distinct scores: every (positive, negative) pair differs
        lambda n, rng: [([float(i) for i in range(n)], [i % 2 for i in range(n)])],
        ProofDomain(with_list=True),
    ),
    "drop_columns": Spec(
        "drop_columns",
        2,
        "every row with the given 0-based column indices removed (an out-of-range index removes nothing)",
        oracle_drop_columns,
        drop_columns_exhaustive,
        drop_columns_cases,
        # one long row, every other position dropped: each membership test scans the list
        lambda n, rng: [(["a" * n], list(range(0, n, 2)))],
        # rows are strings: integer lists cannot reach them, --prove reports unsupported
        ProofDomain(nested=True),
        timed=True,  # the membership scan is one line, its cost is inside list.__contains__
    ),
    "benjamini_hochberg": Spec(
        "benjamini_hochberg",
        1,
        "Benjamini-Hochberg q-values: each p scaled by m / rank, monotone from the top, capped at 1",
        oracle_benjamini_hochberg,
        lambda: ((p,) for p in lists((0, 0.5, 1), 0, 5)),
        benjamini_hochberg_cases,
        # ascending distinct p: the suffix of every rank is the whole rest of the list
        lambda n, rng: [([(i + 1) / (n + 1) for i in range(n)],)],
    ),
    "max_bipartite_matching": Spec(
        "max_bipartite_matching",
        1,
        "largest number of left nodes matched to distinct right neighbours",
        oracle_max_bipartite_matching,
        matching_exhaustive,
        matching_cases,
        # a complete graph on k = min(6, 1 + n // 40) nodes a side: every
        # matching is tried, while augmenting paths stay short
        lambda n, rng: [([list(range(min(6, 1 + n // 40))) for _ in range(min(6, 1 + n // 40))],)],
        # a list of neighbour lists: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
    ),
    "matrix_trace": Spec(
        "matrix_trace",
        1,
        "sum of the main diagonal m[i][i] (rows too short to reach it add nothing)",
        oracle_matrix_trace,
        lambda: ((g,) for r in range(4) for c in range(4) for g in rect_matrices((-1, 0, 2), r, c)),
        matrix_trace_cases,
        # an n x n matrix: the scan reads n^2 cells, the diagonal n
        lambda n, rng: [([[1] * n for _ in range(n)],)],
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
    ),
    "set_matrix_zeroes": Spec(
        "set_matrix_zeroes",
        1,
        "a copy with every row and column that holds a 0 set to 0",
        oracle_set_matrix_zeroes,
        set_matrix_zeroes_exhaustive,
        set_matrix_zeroes_cases,
        # one row of zeros: every zero clears the whole row again
        lambda n, rng: [([[0] * n],)],
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
    ),
    "submatrix_sum_k": Spec(
        "submatrix_sum_k",
        2,
        "number of non-empty rectangles of a rectangular matrix whose cells sum to k",
        oracle_submatrix_sum_k,
        submatrix_sum_k_exhaustive,
        submatrix_sum_k_cases,
        # one row of zeros, k = 0: every column pair is a hit
        lambda n, rng: [([[0] * n], 0)],
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "matrix_power": Spec(
        "matrix_power",
        2,
        "A^k of a square integer matrix for k >= 0 (A^0 is the identity)",
        oracle_matrix_power,
        matrix_power_exhaustive,
        matrix_power_cases,
        # the Fibonacci matrix to the n: n multiplications against log n squarings
        lambda n, rng: [([[1, 1], [1, 0]], n)],
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "determinant": Spec(
        "determinant",
        1,
        "det A of a square integer matrix (the empty matrix gives 1)",
        oracle_determinant,
        determinant_exhaustive,
        determinant_cases,
        determinant_worst,
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "linear_solve": Spec(
        "linear_solve",
        2,
        "x of A x = b as exact Fractions for a square integer A; None when det A = 0",
        oracle_linear_solve,
        linear_solve_exhaustive,
        linear_solve_cases,
        linear_solve_worst,
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "tridiagonal_solve": Spec(
        "tridiagonal_solve",
        4,
        "x of a tridiagonal system (bands a, b, c, right side d) as dense float Gaussian elimination",
        oracle_tridiagonal_solve,
        tridiagonal_solve_exhaustive,
        tridiagonal_solve_cases,
        tridiagonal_solve_worst,
        # four lists of floats: no domain fills the arity, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "nth_permutation": Spec(
        "nth_permutation",
        2,
        "the n-th (0-based) permutation of items in itertools.permutations order, None outside [0, k!)",
        oracle_nth_permutation,
        lambda: (
            (items, n)
            for items in lists((0, 1, "a"), 0, 4)
            for n in range(-1, math.factorial(len(items)) + 1)
        ),
        nth_permutation_cases,
        nth_permutation_worst,
        ProofDomain(with_k=True),
        guarded=True,
    ),
    "count_larger_perms": Spec(
        "count_larger_perms",
        1,
        "how many distinct integers from rearranging the digits of n >= 0 exceed n",
        oracle_count_larger_perms,
        lambda: ((n,) for n in range(0, 2200)),
        lambda rng: [(rng.randint(0, 10 ** rng.randint(1, 6)),) for _ in range(200)],
        count_larger_perms_worst,
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "restricted_strings_count": Spec(
        "restricted_strings_count",
        1,
        "attendance strings of length days over O, A, L with at most one L and no AAA",
        oracle_restricted_strings_count,
        # days <= 8: a scan of 3^8 strings stays inside identify's line budget
        lambda: ((days,) for days in range(9)),
        lambda rng: [(rng.randint(0, 8),) for _ in range(30)],
        # days = min(10, 1 + n // 80): the scan reads 3^days strings, capped
        # inside the line budget
        lambda n, rng: [(min(10, 1 + n // 80),)],
        ProofDomain(with_int=True),
    ),
    "subset_sum_counts": Spec(
        "subset_sum_counts",
        1,
        "for each s in 0..sum(items), how many subsets of items (ints >= 0) sum to s",
        oracle_subset_sum_counts,
        lambda: ((a,) for a in lists((0, 1, 2, 5), 0, 4)),
        # up to 10 items: 2^10 subsets stay inside identify's line budget
        lambda rng: [([rng.randint(0, 9) for _ in range(rng.randint(0, 10))],) for _ in range(100)],
        # k = min(14, 2 + n // 60) small items: the scan visits 2^k subsets,
        # capped inside the line budget
        lambda n, rng: [([rng.randint(1, 3) for _ in range(min(14, 2 + n // 60))],)],
        ProofDomain(nonneg=True),
        guarded=True,
    ),
    "prime_partition_count": Spec(
        "prime_partition_count",
        1,
        "how many multisets of primes sum to n (1 for n == 0, 0 for n < 0)",
        oracle_prime_partition_count,
        # n <= 45: the recursion's partitions stay inside identify's line budget
        lambda: ((n,) for n in range(-3, 46)),
        lambda rng: [(rng.randint(0, 45),) for _ in range(30)],
        # n = min(60, 10 + n // 20): the recursion visits every partition,
        # capped inside the line budget
        lambda n, rng: [(min(60, 10 + n // 20),)],
        ProofDomain(with_int=True),
        guarded=True,
    ),
    "permutation_rank": Spec(
        "permutation_rank",
        1,
        "the 0-based lexicographic rank of perm among the orderings of its distinct items",
        oracle_permutation_rank,
        lambda: distinct_orderings((-1, 0, True, 2, 5), 5),
        lambda rng: (
            [(rng.sample(range(-20, 20), rng.randint(0, 7)),) for _ in range(200)]
            # past prank_fenwick's 40-item gate, so the verifier runs its Fenwick path
            + [(rng.sample(range(-60, 60), k),) for k in (40, 41, 57)]
        ),
        # descending (every later item smaller) and shuffled: the scan rereads
        # each suffix
        lambda n, rng: [(list(range(n, 0, -1)),), (shuffled(n, rng),)],
        ProofDomain(),
        guarded=True,
    ),
    "inverse_permutation": Spec(
        "inverse_permutation",
        1,
        "q with q[perm[i]] == i, for perm a permutation of 0..n-1",
        oracle_inverse_permutation,
        lambda: ((list(p),) for k in range(6) for p in itertools.permutations(range(k))),
        lambda rng: (
            [(shuffled(rng.randint(0, 30), rng),) for _ in range(100)]
            # past invperm_scatter's 32-item gate
            + [(shuffled(rng.randint(32, 40), rng),) for _ in range(3)]
        ),
        # descending and shuffled: each index() walks half the list on average
        lambda n, rng: [(list(range(n - 1, -1, -1)),), (shuffled(n, rng),)],
        ProofDomain(),
        timed=True,  # index() is one line, its O(n) scan is inside list.index
        guarded=True,
    ),
    "is_permutation": Spec(
        "is_permutation",
        2,
        "is b a rearrangement of a (the same items with the same multiplicities, by ==)?",
        oracle_is_permutation,
        lambda: (
            (list(a), list(b)) for a in lists((0, 1, "a"), 0, 3) for b in lists((0, 1, "a"), 0, 3)
        ),
        is_permutation_cases,
        # a rearrangement (every count() runs to the end) of distinct items
        lambda n, rng: [
            (list(range(n)), list(range(n - 1, -1, -1))),
            (shuffled(n, rng), list(range(n))),
        ],
        ProofDomain(with_list=True),
        timed=True,  # count() is one line, its O(n) scan is inside list.count
        guarded=True,
    ),
    "permutation_parity": Spec(
        "permutation_parity",
        1,
        "the sign of a permutation of 0..n-1: 1 for even, -1 for odd",
        oracle_permutation_parity,
        lambda: ((list(p),) for k in range(7) for p in itertools.permutations(range(k))),
        lambda rng: [(shuffled(rng.randint(0, 40), rng),) for _ in range(100)],
        # every pair is read by the inversion scan, whatever the order
        lambda n, rng: [(list(range(n - 1, -1, -1)),), (shuffled(n, rng),)],
        ProofDomain(),
        guarded=True,
    ),
    "triangle_max_path": Spec(
        "triangle_max_path",
        1,
        "the largest top-to-bottom path sum of a triangle, each step to column j or j + 1 (0 when empty)",
        oracle_triangle_max_path,
        triangle_cases,
        lambda rng: [
            ([[rng.randint(-9, 9) for _ in range(i + 1)] for i in range(rng.randint(1, 7))],)
            for _ in range(300)
        ],
        triangle_worst,
        # a triangle is a list of lists: no integer domain reaches it
        ProofDomain(nested=True),
    ),
    "collatz_longest": Spec(
        "collatz_longest",
        1,
        "the start below ub with the longest Collatz chain, the smallest on a tie (0 when ub <= 1)",
        oracle_collatz_longest,
        lambda: ((ub,) for ub in range(-2, 130)),
        lambda rng: [(rng.randint(0, 400),) for _ in range(100)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "square_digit_chain_count": Spec(
        "square_digit_chain_count",
        1,
        "how many starts below limit reach 89 by repeatedly summing the squares of their digits",
        oracle_square_digit_chain_count,
        lambda: ((limit,) for limit in range(-2, 200)),
        lambda rng: [(rng.randint(0, 2000),) for _ in range(60)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,  # the DP reads str(limit)'s digits: exact ints only
    ),
    "digit_count_upto": Spec(
        "digit_count_upto",
        2,
        "how many times the digit d (0..9) is written in 1..n (Euler 156's f(n, d))",
        oracle_digit_count_upto,
        lambda: ((n, d) for n in range(-2, 260) for d in range(10)),
        lambda rng: [(rng.randint(0, 5000), rng.randint(0, 9)) for _ in range(60)],
        lambda n, rng: [(n, 1), (n, 0)],
        ProofDomain(nested=True),
        guarded=True,  # the position count assumes exact int n and d
    ),
    "next_poly_terms": Spec(
        "next_poly_terms",
        1,
        "for each prefix of ys (ints, the values at x = 1..k), the value at k + 1 of the "
        "lowest-degree polynomial through it (Euler 101's OP(k, k + 1))",
        oracle_next_poly_terms,
        next_poly_cases,
        lambda rng: (
            [([rng.randint(-20, 20) for _ in range(rng.randint(0, 12))],) for _ in range(60)]
            + [
                ([rng.randint(-(10**20), 10**20) for _ in range(rng.randint(1, 8))],)
                for _ in range(20)
            ]
        ),
        lambda n, rng: [([rng.randint(-9, 9) for _ in range(min(NEXT_POLY_MAX_LEN, 4 + n // 4))],)],
        ProofDomain(),
        guarded=True,  # the difference table assumes exact int items
    ),
    "sort_by_key": Spec(
        "sort_by_key",
        2,
        "rows (dicts) sorted stably by the field k (int, float or str values)",
        oracle_sort_by_key,
        sort_by_key_exhaustive,
        sort_by_key_cases,
        lambda n, rng: [([{"a": v, "b": i} for i, v in enumerate(s)], "a") for s in shapes(n, rng)],
        # a list of dicts: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        items=ItemOrder.TOTAL,
    ),
    "cube_roots_of_unity_count": Spec(
        "cube_roots_of_unity_count",
        1,
        "how many residues x mod n have x^3 == 1 (mod n); 0 for n < 1",
        oracle_cube_roots_of_unity_count,
        lambda: ((n,) for n in range(-3, 400)),
        lambda rng: [(rng.randint(0, 5000),) for _ in range(60)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,  # the factorization assumes an exact int n
    ),
    "farey_count_between": Spec(
        "farey_count_between",
        1,
        "Euler 73: how many reduced fractions lie strictly between 1/3 and 1/2 with "
        "denominator <= limit",
        oracle_farey_count_between,
        lambda: ((n,) for n in range(-2, 120)),
        lambda rng: [(rng.randint(0, 300),) for _ in range(40)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,  # the sieve assumes an exact int limit
    ),
    "banded_solve": Spec(
        "banded_solve",
        2,
        "x of A x = d as dense float Gaussian elimination without pivoting (A often banded)",
        oracle_banded_solve,
        banded_solve_exhaustive,
        banded_solve_cases,
        banded_solve_worst,
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
    "chinese_remainder": Spec(
        "chinese_remainder",
        2,
        "smallest x >= 0 with x = r_i (mod m_i) for every i (m_i >= 1); None if there is none",
        oracle_chinese_remainder,
        # single moduli, then every pair below 7 with residues 0..5, then triples
        # over 2..4: the products stay small enough for identify's line budget
        lambda: itertools.chain(
            (([r], [m]) for m in range(1, 6) for r in range(6)),
            (
                (list(rs), list(ms))
                for ms in itertools.product(range(1, 7), repeat=2)
                for rs in itertools.product(range(6), repeat=2)
            ),
            (
                (list(rs), list(ms))
                for ms in itertools.product((2, 3, 4), repeat=3)
                for rs in itertools.product((0, 1, 2), repeat=3)
            ),
            (([], []),),
        ),
        chinese_remainder_cases,
        # coprime moduli near n, and an unsolvable pair: the scan walks ~n^2 steps
        lambda n, rng: [([1, 2], [n, n + 1]), ([0, 1], [n, 2 * n])],
        ProofDomain(with_list=True),
        guarded=True,  # the merge assumes exact ints, anything else takes the scan
    ),
    "sqrt_cf_period": Spec(
        "sqrt_cf_period",
        1,
        "the period of the continued fraction of sqrt(n), 0 for a perfect square (n >= 0)",
        oracle_sqrt_cf_period,
        # every n below 151 (the float64 decoy's first miss is 139) plus the
        # long periods the worst model rides: the block decoys need 819
        lambda: itertools.chain(
            ((n,) for n in range(0, 151)),
            ((n,) for n in (139, 819, 991, 1726, 2311)),
        ),
        sqrt_cf_cases,
        lambda n, rng: [(sqrt_cf_worst(n),)],
        ProofDomain(with_int=True),
        guarded=True,  # the recurrence assumes an exact int n, else the floats
    ),
    "pell_min_x": Spec(
        "pell_min_x",
        1,
        "smallest x > 1 with x^2 - D y^2 = 1 for an integer y >= 1 (D >= 2, a non-square)",
        oracle_pell_min_x,
        # non-squares only, every one below 61: the y-scan over the whole set
        # stays inside identify's line budget (the largest y is 9100 at D = 53)
        lambda: ((d,) for d in range(2, 61) if math.isqrt(d) ** 2 != d),
        pell_cases,
        # D = (n + 1)^2 + 1 has the fundamental solution (x, y) = (2(n+1)^2 + 1,
        # 2(n+1)): the scan pays 2(n+1) steps, one per unit of size
        lambda n, rng: [((n + 1) ** 2 + 1,)],
        ProofDomain(with_int=True),
        guarded=True,  # the convergents assume an exact int D, else the scan
    ),
    "tetration_mod": Spec(
        "tetration_mod",
        3,
        "a tetrated k times (a tower of k a's, 0 of them is 1), mod m (m >= 1)",
        oracle_tetration_mod,
        # every reachable (a, k): a below 6 to height 3, 2 to height 5
        lambda: itertools.chain(
            ((a, k, m) for a in range(6) for k in range(4) for m in range(1, 9)),
            ((2, k, m) for k in (4, 5) for m in range(1, 13)),
            ((3, 3, m) for m in range(1, 9)),
            ((4, 3, m) for m in range(1, 9)),
            ((5, 3, m) for m in range(1, 9)),
        ),
        tetration_cases,
        # the exact tower of 2 at height min(5, 1 + n // 250): the height, and
        # so the work inside the C pow, jumps at the timing sizes (2 tetrated 5
        # times is 19729 digits), so the clock is the only honest measure
        lambda n, rng: [(2, min(5, 1 + n // 250), 10**6 + 3)],
        ProofDomain(nested=True),
        timed=True,
        guarded=True,  # the phi tower assumes exact ints, anything else the tower
    ),
    "digit_sum_constrained_count": Spec(
        "digit_sum_constrained_count",
        2,
        "how many numbers with `digits` digits (no leading zero) have every 3 consecutive digits summing "
        "<= bound (Euler 164's shape); 0 when digits < 1",
        oracle_digit_sum_constrained_count,
        # digits 1..3 over every window bound (and beyond 27: all numbers pass),
        # the enumeration stays inside identify's line budget
        lambda: ((d, s) for d in range(1, 4) for s in range(-1, 28)),
        digit_sum_cases,
        # digits = min(5, 1 + n // 50): the enumeration pays 9 * 10^(d-1)
        # numbers, the DP pays 90 states per position
        lambda n, rng: [(min(5, 1 + n // 50), 9)],
        ProofDomain(nested=True),
        guarded=True,  # the DP assumes exact ints, anything else the scan
    ),
    "closest_pair_points": Spec(
        "closest_pair_points",
        1,
        "the smallest squared distance between two 2D points [x, y]; inf without a pair",
        oracle_closest_pair_points,
        # every list up to length 3 over a 2x2 grid and length 4 over 3 points
        # (duplicates included), plus the strip decoy's spread-out five
        lambda: itertools.chain(
            (
                ([list(p) for p in ps],)
                for k in range(4)
                for ps in itertools.product(((0, 0), (0, 1), (1, 0), (1, 1)), repeat=k)
            ),
            (
                ([list(p) for p in ps],)
                for ps in itertools.product(((0, 0), (0, 1), (1, 0)), repeat=4)
            ),
            (([[0, 0], [0, 3], [0, 4], [1, 1], [2, 3]],),),
        ),
        closest_pair_points_cases,
        # two vertical lines a unit apart: the closest pair sits across the
        # midline, the strip holds every point
        lambda n, rng: [([[0, i] for i in range(n // 2)] + [[1, i] for i in range(n // 2)],)],
        ProofDomain(nested=True),
        guarded=True,  # the divide and conquer assumes exact int coordinates
    ),
    "is_bipartite": Spec(
        "is_bipartite",
        1,
        "True if the undirected graph (every edge listed in both rows, self-loops allowed) has a 2-colouring",
        oracle_is_bipartite,
        bipartite_exhaustive,
        bipartite_cases,
        # the complete graph on min(12, 2 + n // 12) nodes: the colouring
        # enumeration pays 2^n masks, the BFS one pass
        lambda n, rng: [([[v for v in range(k) if v != k] for k in range(min(12, 2 + n // 12))],)],
        ProofDomain(nested=True),
    ),
    "longest_dag_path": Spec(
        "longest_dag_path",
        1,
        "the number of edges on the longest directed path of a DAG (adj[u] lists u's successors)",
        oracle_longest_dag_path,
        # every DAG on n <= 3 nodes: each edge set over the pairs i < j
        lambda: (
            (
                [
                    [v for v in range(u + 1, k) if mask >> (v * (v - 1) // 2 + u) & 1]
                    for u in range(k)
                ],
            )
            for k in range(4)
            for mask in range(1 << (k * (k - 1) // 2))
        ),
        dag_cases,
        # a chain: every start walks to the end, and each step rescans the path
        lambda n, rng: [([[i + 1] for i in range(n - 1)] + [[]],)],
        ProofDomain(nested=True),
    ),
    "stable_matching": Spec(
        "stable_matching",
        2,
        "the donor-optimal stable matching: the recipient of each donor, among the perfect matchings with "
        "no blocking pair (Gale-Shapley with the donors proposing)",
        oracle_stable_matching,
        stable_matching_exhaustive,
        stable_matching_cases,
        # n = min(5, 1 + n // 60) square profiles (rows reversed: the donors
        # all want the top recipient): the permutation scan pays n! matchings,
        # the proposals at most n^2
        lambda n, rng: [
            (
                [list(range(min(5, 1 + n // 60) - 1, -1, -1))] * min(5, 1 + n // 60),
                [list(range(min(5, 1 + n // 60)))] * min(5, 1 + n // 60),
            )
        ],
        ProofDomain(nested=True),
    ),
    "continued_fraction": Spec(
        "continued_fraction",
        2,
        "Euclidean partial quotients of x / y (y != 0), floor division",
        oracle_continued_fraction,
        lambda: ((x, y) for x in range(-4, 5) for y in range(-4, 5) if y != 0),
        continued_fraction_cases,
        # consecutive Fibonacci numbers: n quotients of 1, the slowest Euclid case
        continued_fraction_worst,
        # two integer arguments: integer lists cannot reach them, --prove reports unsupported
        ProofDomain(nested=True),
    ),
    "strongly_connected_components": Spec(
        "strongly_connected_components",
        1,
        "strongly connected components of a digraph (adj[u] lists u's successors), "
        "each node labelled by the smallest node of its component",
        oracle_strongly_connected_components,
        scc_exhaustive,
        scc_cases,
        # one directed cycle: every node reaches every other, so the reference
        # scans n times while Tarjan walks the graph once
        lambda n, rng: [([[(i + 1) % n] for i in range(n)],)],
        ProofDomain(nested=True),
    ),
    "bridges": Spec(
        "bridges",
        1,
        "edges whose removal disconnects their endpoints, ascending as [u, v] pairs "
        "(an undirected graph, each edge listed in both rows)",
        oracle_bridges,
        undirected_exhaustive,
        undirected_cases,
        # a path: every edge is a bridge, and the reference re-checks connectivity
        # for each of them
        lambda n, rng: [(_path_graph(n),)],
        ProofDomain(nested=True),
    ),
    "articulation_points": Spec(
        "articulation_points",
        1,
        "vertices whose removal leaves more connected components, ascending "
        "(an undirected graph, each edge listed in both rows)",
        oracle_articulation_points,
        undirected_exhaustive,
        undirected_cases,
        # a path: every inner vertex is a cut vertex, and the reference recounts
        # components for each of them
        lambda n, rng: [(_path_graph(n),)],
        ProofDomain(nested=True),
    ),
    "eulerian_trail": Spec(
        "eulerian_trail",
        1,
        "True if one trail uses every edge exactly once "
        "(an undirected graph, each edge listed in both rows, self-loops allowed)",
        oracle_eulerian_trail,
        undirected_exhaustive,
        eulerian_cases,
        eulerian_worst,
        ProofDomain(nested=True),
    ),
    "minimum_spanning_tree": Spec(
        "minimum_spanning_tree",
        2,
        "total weight of the lightest spanning tree of n nodes, None when disconnected "
        "(n <= 1 is 0; edges are [u, v, weight])",
        oracle_minimum_spanning_tree,
        mst_exhaustive,
        mst_cases,
        # a path: every Prim step rescans every edge for the one crossing edge
        lambda n, rng: [(max(2, n), [[i, i + 1, (i * 7) % 5 + 1] for i in range(max(2, n) - 1)])],
        ProofDomain(nested=True),
    ),
    "max_flow": Spec(
        "max_flow",
        3,
        "maximum flow value from s to t, adj[u] = [[v, capacity], ...]",
        oracle_max_flow,
        max_flow_exhaustive,
        max_flow_cases,
        max_flow_worst,
        ProofDomain(nested=True),
    ),
    "from_chunks": Spec(
        "from_chunks",
        1,
        "integer from little-endian base-10 chunks: sum chunks[i] * 10**i",
        oracle_from_chunks,
        from_chunks_exhaustive,
        from_chunks_cases,
        from_chunks_worst,
        # the work hides in big-int arithmetic inside C: the clock sees the
        # growing accumulator that line counts cannot
        timed=True,
    ),
    "largest_idempotent": Spec(
        "largest_idempotent",
        1,
        "the largest a < n with a^2 == a (mod n) (Euler 407's M(n)); 0 for n < 2",
        oracle_largest_idempotent,
        # small n, then the replacement's factored path past its 2048 cutover
        lambda: ((n,) for n in itertools.chain(range(-3, 300), range(2040, 2120), (4290, 6006))),
        lambda rng: [(rng.randint(0, 6000),) for _ in range(60)],
        largest_idempotent_worst,
        ProofDomain(with_int=True),
        guarded=True,  # the factorization assumes an exact int n
    ),
    "column_agreement_pairs": Spec(
        "column_agreement_pairs",
        1,
        "over every pair of equal-length rows, how many columns agree, summed",
        oracle_column_agreement_pairs,
        column_agreement_exhaustive,
        column_agreement_cases,
        lambda n, rng: [
            ([[rng.randrange(50) for _ in range(4)] for _ in range(n)],),
            ([[7] * 4 for _ in range(n)],),
        ],
        ProofDomain(nested=True),
        guarded=True,  # counting by value needs hashable items and transitive ==
    ),
    "pairwise_gap_sum": Spec(
        "pairwise_gap_sum",
        1,
        "sum of |a[j] - a[i]| over i < j",
        oracle_pairwise_gap_sum,
        lambda: ((a,) for a in lists((-2, 0, 1, 5), 0, 5)),
        lambda rng: [
            ([rng.choice((-7, 0, 1, 3, 10, 0.5, True)) for _ in range(rng.randint(0, 20))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        guarded=True,  # float sums depend on the order of the additions
    ),
    "shortest_cover_length": Spec(
        "shortest_cover_length",
        1,
        'length of the shortest prefix whose overlapping occurrences cover the string ("" is 0)',
        oracle_shortest_cover_length,
        lambda: (
            ("".join(t),)
            for t in itertools.chain(lists(("a", "b"), 0, 8), lists(("a", "b", "c"), 3, 5))
        ),
        shortest_cover_cases,
        # every prefix of the run fails only at the last letter
        lambda n, rng: [("a" * (n - 1) + "b",), ("ab" * (n // 2) + "b",), ("a" * n,)],
        ProofDomain(nested=True),
    ),
    "interval_coloring": Spec(
        "interval_coloring",
        1,
        "per span [start, end), the smallest color free at its start (spans taken in start order)",
        oracle_interval_coloring,
        lambda: (
            (w,) for w in lists(tuple((s, e) for s in range(3) for e in range(s + 1, 4)), 0, 4)
        ),
        lambda rng: [
            (
                [
                    (s, s + rng.randint(1, 6))
                    for s in (rng.randint(-5, 10) for _ in range(rng.randint(0, 15)))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            ([(i, i + n) for i in range(n)],),  # all overlap: one color each
            ([(i, i + 1) for i in range(n)],),
            ([(rng.randrange(n), n + rng.randrange(n)) for _ in range(n)],),
        ],
        ProofDomain(nested=True),
    ),
    "affine_prefix": Spec(
        "affine_prefix",
        2,
        "last index of the longest prefix of (xs[i], ys[i]) on one affine line",
        oracle_affine_prefix,
        lambda: ((xs, ys) for xs in lists((-1, 0, 1), 0, 3) for ys in lists((-1, 0, 1), 0, 3)),
        lambda rng: [
            (
                [rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],
                [rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],
            )
            for _ in range(300)
        ],
        # a long collinear prefix broken only at the very end: the per-prefix
        # refit pays for every prefix, the carried anchor stops once
        lambda n, rng: [
            (list(range(n)), [2 * i + 1 for i in range(n)]),
            (list(range(n)), [2 * i + 1 for i in range(n - 1)] + [10**9]),
            ([0] * n, list(range(n))),  # same x, different y: stops at once
            ([rng.randint(-50, 50) for _ in range(n)], [rng.randint(-50, 50) for _ in range(n)]),
        ],
        ProofDomain(with_list=True),
    ),
    "van_eck": Spec(
        "van_eck",
        1,
        "the first n terms of Van Eck's sequence (A181391): after 0, the distance back to the "
        "previous occurrence of the last term, 0 when it is new",
        oracle_van_eck,
        lambda: ((n,) for n in range(-3, 26)),
        lambda rng: [(rng.randint(-5, 150),) for _ in range(120)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
    ),
    "self_numbers": Spec(
        "self_numbers",
        1,
        "the self numbers (A003052) in 1..n: k with no j >= 1 such that j + digit sum(j) == k",
        oracle_self_numbers,
        lambda: ((n,) for n in range(-3, 80)),
        lambda rng: [(rng.randint(-5, 600),) for _ in range(80)],
        lambda n, rng: [(n,)],
        ProofDomain(with_int=True),
        guarded=True,  # the sieve assumes an exact int n (%, // on its digits)
    ),
    "modular_inverse": Spec(
        "modular_inverse",
        2,
        "smallest x in 0..m-1 with a*x == 1 (mod m), or None",
        oracle_modular_inverse,
        lambda: ((a, m) for a in range(-4, 5) for m in range(-2, 7)),
        lambda rng: [(rng.randint(-50, 50), rng.randint(1, 200)) for _ in range(150)],
        # a = m - 1: its inverse is m - 1, the scan's last residue, while the gcd loop takes log m
        lambda n, rng: [(max(n, 2) - 1, max(n, 2))],
        ProofDomain(nested=True),
        guarded=True,
    ),
    "pairwise_xor_sum": Spec(
        "pairwise_xor_sum",
        1,
        "sum of a[i] ^ a[j] over i < j",
        oracle_pairwise_xor_sum,
        lambda: ((a,) for a in lists((-1, 0, 1, 2), 0, 4)),
        lambda rng: [
            ([rng.choice((-3, -1, 0, 1, 2, 5, True)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        # values below n: about log n bits, so the per-bit pass is n log n against
        # the pair scan's n^2
        lambda n, rng: [
            ([rng.randrange(n) for _ in range(n)],),
            ([rng.randrange(4) for _ in range(n)],),
        ],
        ProofDomain(with_list=True),
        guarded=True,
    ),
    "min_swaps": Spec(
        "min_swaps",
        1,
        "fewest swaps of two items that sort a permutation of 0..n-1",
        oracle_min_swaps,
        lambda: ((list(p),) for k in range(5) for p in itertools.permutations(range(k))),
        lambda rng: [(rng.sample(range(n), n),) for n in (rng.randint(0, 40) for _ in range(80))],
        # reversed: selection sort scans the whole tail for every position
        lambda n, rng: [(list(range(n - 1, -1, -1)),)],
        ProofDomain(),
        guarded=True,
    ),
    "milp": Spec(
        "milp",
        3,
        "binary MILP optimum: max c.x over x in {0, 1}^n with A.x <= b (None if infeasible)",
        oracle_milp,
        milp_exhaustive,
        milp_cases,
        milp_worst,
        ProofDomain(nested=True),
        timed=True,
        guarded=True,
    ),
    "pslq": Spec(
        "pslq",
        1,
        "shortest primitive integer relation of a list of ints (squared norm, then "
        "lexicographic), or None: the smallest c != 0 with sum c_i a_i == 0",
        oracle_pslq,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 5)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 6))],) for _ in range(300)
        ],
        # powers of two: no relation inside the B = 1 box (binary uniqueness),
        # then the first one at B = 2, so the box scan visits ~5^k vectors while
        # the lattice reduction finds it in a few row operations
        lambda n, rng: [([2**i for i in range(min(6, 2 + n // 40))],)],
        guarded=True,
    ),
    "connected_components": Spec(
        "connected_components",
        2,
        "component label per node (the smallest node of its component) after linking the edges",
        oracle_connected_components,
        connected_components_exhaustive,
        connected_components_cases,
        connected_components_worst,
    ),
    "repeated_item": Spec(
        "repeated_item",
        1,
        "is some item in the list of the items before it? (list `in`: identity, then ==)",
        oracle_repeated_item,
        # 1 == True, a shared NaN object, a string and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 4)),
        repeated_item_cases,
        # no repeat: every item is compared with all the items before it
        lambda n, rng: [(list(range(n)),), (rng.sample(range(10 * n), n),)],
        timed=True,  # `x in seen` hides the scan in C
    ),
    "remove_occurrences": Spec(
        "remove_occurrences",
        2,
        "items of a after removing one occurrence per item of b, in order "
        "(list `in`: identity, then ==)",
        oracle_remove_occurrences,
        # 1 == True, a shared NaN object, a string and an unhashable list on either side
        lambda: (
            (a, b)
            for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 3)
            for b in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 2)
        ),
        remove_occurrences_cases,
        # every request is the last remaining item: each scan walks the rest
        lambda n, rng: [
            (list(range(n)), list(range(n - 1, -1, -1))),
            (list(range(n)), [0] * n),
            (list(range(n)), [n] * n),
        ],
        ProofDomain(with_list=True),
        timed=True,
    ),
    "bfs_distances": Spec(
        "bfs_distances",
        1,
        "shortest edge counts from node 0 in an unweighted directed graph, -1 if unreachable",
        oracle_bfs_distances,
        bfs_distances_exhaustive,
        bfs_distances_cases,
        # the reverse chain makes the relaxation pass advance one node at a
        # time: O(n) passes over O(n) edges; the BFS is one pass
        lambda n, rng: [
            ([[n - 1]] + [[i - 1] for i in range(1, n)] if n else [],),
            ([[i for i in range(1, n)]] + [[] for _ in range(n - 1)] if n else [],),
        ],
        ProofDomain(nested=True),
    ),
    "like_match": Spec(
        "like_match",
        2,
        "whether value matches the SQL LIKE pattern (% any run, _ one character, "
        "the rest literal and case-insensitive); a non-str value matches nothing",
        oracle_like_match,
        like_match_exhaustive,
        like_match_cases,
        # one % mid-pattern and many stars: the DP table pays every cell,
        # the greedy two-pointer one step per character
        lambda n, rng: [
            ("a" * n, "a" * (n // 2) + "%" + "a" * (n // 2)),
            ("a" * n, "%a" * (n // 2)),
        ],
        ProofDomain(nested=True),
    ),
    "order_rows": Spec(
        "order_rows",
        2,
        "rows (dicts) sorted stably by each (column, descending) key, least "
        "significant first; None or missing sorts last in either direction",
        oracle_order_rows,
        order_rows_exhaustive,
        order_rows_cases,
        # reversed rows make bubble sort do every swap; the stable sorted form
        # is O(n log n) per key
        lambda n, rng: [
            ([{"a": n - 1 - i, "b": i} for i in range(n)], [("a", False)]),
            ([{"a": i % 5, "b": i} for i in range(n)], [("a", True), ("b", False)]),
        ],
        ProofDomain(nested=True),
    ),
    "first_true": Spec(
        "first_true",
        3,
        "smallest integer x in lo..hi with predicate(x) true, or None "
        "(predicate monotone: false then true)",
        oracle_first_true,
        first_true_exhaustive,
        first_true_cases,
        # the threshold sits at the far end: the scan calls the predicate n + 1
        # times, the bisection log2(n + 1) times
        lambda n, rng: [(0, n, lambda x: x >= n)],
        ProofDomain(nested=True),
    ),
    "group_rows": Spec(
        "group_rows",
        2,
        "rows (dicts) grouped by the tuple of `columns` values, groups in "
        "first-appearance order, each with its columns and a count",
        oracle_group_rows,
        group_rows_exhaustive,
        group_rows_cases,
        # every key distinct: the linear scan pays for all earlier groups
        lambda n, rng: [
            ([{"a": i, "b": i} for i in range(n)], ["a"]),
            ([{"a": i % 7, "b": i} for i in range(n)], ["a", "b"]),
        ],
        ProofDomain(nested=True),
    ),
    "walsh_hadamard_transform": Spec(
        "walsh_hadamard_transform",
        1,
        "for every a < n, the sum of f[x] * (-1)^popcount(a & x) over x < n (the Walsh spectrum)",
        oracle_walsh_hadamard_transform,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 5)),
        walsh_hadamard_cases,
        # +-1 vectors (a Boolean function's signs), a ramp and a non power of two
        lambda n, rng: [
            ([rng.choice((-1, 1)) for _ in range(n)],),
            (list(range(n)),),
            ([rng.randint(-5, 5) for _ in range(n + 1)],),
        ],
        guarded=True,
    ),
    "travelling_salesman": Spec(
        "travelling_salesman",
        1,
        "cost of the cheapest closed tour through every node of a square int cost matrix (TSP)",
        oracle_travelling_salesman,
        travelling_salesman_exhaustive,
        travelling_salesman_cases,
        travelling_salesman_worst,
        # a list of rows: integer lists cannot reach it, --prove reports unsupported
        ProofDomain(nested=True),
        guarded=True,
    ),
}
