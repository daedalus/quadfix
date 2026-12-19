"""Tests for comparison_sort: any total order, not only bounded ints."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.analysis import _int_guard

SPEC = "comparison_sort"
WIDE = 10**15  # counting sort would allocate a list this long
NAN = float("nan")

BUBBLE = """
def bubble(a):
    a = list(a)
    n = len(a)
    for i in range(n):
        for j in range(n - 1 - i):
            if a[j] > a[j + 1]:
                a[j], a[j + 1] = a[j + 1], a[j]
    return a
"""
# surface form: heap sort through heapq, imported inside the body
HEAP = """
def heap_sort(a):
    import heapq
    h = list(a)
    heapq.heapify(h)
    return [heapq.heappop(h) for _ in range(len(h))]
"""


def reference(a):
    """Repeated minimum extraction, independent of sorted() (Rule 27)."""
    rest, out = list(a), []
    while rest:
        m = 0
        for i in range(1, len(rest)):
            if rest[i] < rest[m]:
                m = i
        out.append(rest.pop(m))
    return out


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def rewrite(tmp_path, src, name):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", src, opts(rewrite=str(out)))
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    return report, ns[name]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_control_reference_passes_the_spec():
    assert acl.SPECS[SPEC].verify(reference)[0] is None


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    ([], []),
    ([3, 1, 2], [1, 2, 3]),
    ([2, 2, 1], [1, 2, 2]),
    (["b", "a", ""], ["", "a", "b"]),
    ([0.5, -1, 0], [-1, 0, 0.5]),
    ([(1, 0), (0, 2)], [(0, 2), (1, 0)]),
    ([WIDE, 0], [0, WIDE]),
]


@pytest.mark.parametrize("a, want", HAND)
def test_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(list(a)) == want
    assert reference(a) == want
    for name in impls(False):
        assert lib(name)(list(a)) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [7],
        [1, 1, 1],
        [-3, -1, -2],
        [True, 0, 1],  # 1 == True
        [0.0, -0.0],
        ["", "a", "A"],
        [(0,), ()],
        [WIDE, -WIDE, 0],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.SPECS[SPEC].oracle(list(a))
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(a),)) == ("ok", expected), name


def test_library_does_not_mutate_its_input():
    a = [3, 1, 2]
    for name in impls(False):
        lib(name)(a)
        assert a == [3, 1, 2], name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # set() drops the repeat
    assert lib("cmpsort_set_decoy")([0, 0]) == [0]
    # the right run's tail is never copied
    assert lib("cmpsort_merge_tail_decoy")([0, 1]) == [0]
    assert acl.SPECS[SPEC].oracle([0, 0]) == [0, 0]
    assert acl.SPECS[SPEC].oracle([0, 1]) == [0, 1]


def test_counting_sort_is_not_a_comparison_sort():
    # ints only: the str cases separate the two specs
    assert acl.SPECS[SPEC].verify(lib("csort_counting"))[0] is not None


# -- growth: the slow references are quadratic in lines, merge sort is not ---
def test_slow_references_are_quadratic():
    spec = acl.SPECS[SPEC]
    for name in ("cmpsort_gnome", "cmpsort_cocktail", "cmpsort_odd_even", "cmpsort_shift"):
        assert acl.measure_growth(lib(name), spec, [50, 100, 200]).slope > 1.5, name


def test_merge_sort_is_subquadratic():
    spec = acl.SPECS[SPEC]
    assert acl.measure_growth(lib("cmpsort_merge"), spec, [50, 100, 200]).slope < 1.5


# -- wiring: --run picks comparison_sort and the builtin ---------------------
def test_bubble_sort_is_identified_and_rewritten(tmp_path):
    report, bubble = rewrite(tmp_path, BUBBLE, "bubble")
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library cmpsort_builtin"
    assert bubble([3, 1, 2]) == [1, 2, 3]


def test_heap_sort_surface_form_is_identified():
    fn = acl.load(HEAP, "test:heap")
    assert acl.identify(fn, 3_000_000)[0] == SPEC


# -- adversarial: inputs with no total order keep the original ----------------
def test_nan_input_keeps_the_original_order(tmp_path):
    _report, fast = rewrite(tmp_path, BUBBLE, "bubble")
    slow = acl.load(BUBBLE, "test:bubble")
    a = [NAN, 1.0, 0.0, 2.0, 1.0]
    assert repr(fast(list(a))) == repr(slow(list(a)))


def test_regression_counting_sort_wide_range_memory():
    # [0, 10**15] allocated 10**15 counters: MemoryError, not [0, 10**15]
    assert lib("csort_counting")([WIDE, 0]) == [0, WIDE]


def test_regression_rewritten_bubble_sort_wide_range(tmp_path):
    _report, bubble = rewrite(tmp_path, BUBBLE, "bubble")
    assert bubble([WIDE, 0]) == [0, WIDE]


def test_counting_sort_oracle_rejects_non_ints():
    # the split that keeps the two specs distinct for identify()
    assert acl.run_safe(acl.SPECS["counting_sort"].oracle, (["a"],)) == ("raise", "TypeError")
    assert acl.SPECS["counting_sort"].oracle([True, -1]) == [-1, True]


# -- fast path for floats and str: a total order, so sorted() agrees ----------
class _Pair(tuple):
    def __lt__(self, other):  # a reversed order: must keep the original
        return tuple.__gt__(self, other)


class _Text(str):
    def __lt__(self, other):  # a reversed order: must keep the original
        return str.__gt__(self, other)


def outcome(fn, a):
    """fn's result or exception name on a copy of a; run_safe's copy_args would
    turn a tuple subclass into a plain tuple."""
    try:
        return ("ok", fn(list(a)))
    except TypeError as e:
        return ("raise", type(e).__name__)


def counted(tmp_path):
    """The rewritten bubble sort, with its fast helper wrapped in a call counter."""
    _report, bubble = rewrite(tmp_path, BUBBLE, "bubble")
    ns = bubble.__globals__
    helper = ns["_quadfix_bubble"]
    calls = []

    def spy(a):
        calls.append(a)
        return helper(a)

    ns["_quadfix_bubble"] = spy
    return bubble, calls


@pytest.mark.parametrize(
    "a",
    [
        [2.5, -1.0, 0.0, 7.0],
        [1, 0.5, True, -0.0],  # ints beside floats: exact comparisons
        [float("inf"), -float("inf"), 1e300, 0.0],
        ["b", "", "a", "ab"],
        [3, 1, 2],
    ],
)
def test_float_and_str_sorts_take_the_fast_path(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert bubble(list(a)) == slow(list(a))
    assert len(calls) == 1


@pytest.mark.parametrize(
    "a",
    [
        [1.0, NAN, 0.0, 2.0],  # no total order
        [1, "a", 0, "b"],  # raises in the original
        [_Text("a"), _Text("b"), _Text("c"), _Text("")],  # a str subclass may reorder
        [(1,), (0,), (2,), ()],  # below TOTAL_TUPLES_MIN
        [frozenset({1}), frozenset(), frozenset({0}), frozenset({2})],  # a partial order
        [2.5, -1.0, 0.0],  # below TOTAL_ORDER_MIN: the guard costs more than it saves
        ["b", "a"],
    ],
)
def test_unordered_items_keep_the_original(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(bubble, a)) == repr(outcome(slow, a))
    assert calls == []


@pytest.mark.parametrize(
    "a",
    [
        [(1,), (0,), (2,), ()] * 4,
        [(1, "b"), (0, "c"), (1, "a"), (0,)] * 4,  # same kind per position
        [(0.5, 2), (0.5,), (-1, True), (1e9, 0)] * 4,
    ],
)
def test_tuple_sorts_take_the_fast_path(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert bubble(list(a)) == slow(list(a))
    assert len(calls) == 1


@pytest.mark.parametrize(
    "a",
    [
        [(1.0,), (NAN,), (0.0,), (2.0,)] * 4,  # NaN inside a tuple
        [(1,), ("a",), (0,), ("b",)] * 4,  # number beside str at position 0
        [((1,),), ((0,),), ((2,),), ((3,),)] * 4,  # nested tuples
        [(1, [0]), (0, [1]), (2, [2]), (3, [3])] * 4,  # a list inside
        [_Pair((1,)), _Pair((0,)), _Pair((2,)), _Pair((3,))] * 4,  # a tuple subclass
        [(1,), [0], (2,), (3,)] * 4,  # a list beside tuples
        [(1,), (0,), (2,), ()] * 3,  # below TOTAL_TUPLES_MIN
    ],
)
def test_unordered_tuples_keep_the_original(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(bubble, a)) == repr(outcome(slow, a))
    assert calls == []


def test_control_int_only_spec_keeps_the_int_guard():
    # counting_sort declares no total order: its guard admits ints only
    assert acl.SPECS["counting_sort"].items is acl.ItemOrder.EXACT_INT
    cond = _int_guard([("a", {acl.ArgShape.FLAT})], acl.ItemOrder.EXACT_INT)
    assert "float" not in cond and "str" not in cond
    total = _int_guard([("a", {acl.ArgShape.FLAT})], acl.ItemOrder.TOTAL)
    assert "_v == _v" in total and "str" in total
    tuples = _int_guard([("a", {acl.ArgShape.FLAT})], acl.ItemOrder.TOTAL, ordered_check="chk")
    assert "chk(a)" in tuples and "chk" not in total


@pytest.mark.parametrize(
    "x, ok",
    [
        ([], True),
        ([(), (1, "a"), (0.5,)], True),
        ([(1,), ("a",)], False),
        ([(NAN,)], False),
        ([((1,),)], False),
        ([_Pair((1,))], False),
        ([(1,), 1], False),
    ],
)
def test_ordered_tuples_checker(x, ok):
    ns: dict = {}
    exec(acl.ordered_tuples_source("chk"), ns)  # noqa: S102
    assert ns["chk"](x) is ok


def test_falsification_str_difference_withdraws_the_total_guard():
    # a rewrite that differs on str items gets the int-only guard back
    slow = acl.load(BUBBLE, "test:bubble")

    def odd(a):
        return sorted(a, reverse=bool(a) and a[0].__class__ is str)

    def odd_tuples(a):
        return sorted(a, reverse=bool(a) and a[0].__class__ is tuple)

    spec = acl.SPECS[SPEC]
    assert acl.total_order_holds(slow, lib("cmpsort_builtin"), spec, 100_000)
    assert not acl.total_order_holds(slow, odd, spec, 100_000)
    assert not acl.total_order_holds(slow, odd_tuples, spec, 100_000)


# -- frozensets: only a chain under inclusion is totally ordered ---------------
class _Bag(frozenset):
    def __lt__(self, other):  # a reversed order: must keep the original
        return frozenset.__gt__(self, other)


def chain(n):
    """n nested prefixes of range(5), shuffled by a seeded RNG: a chain."""
    rng = random.Random(n)
    out = [frozenset(range(rng.randint(0, 5))) for _ in range(n)]
    rng.shuffle(out)
    return out


@pytest.mark.parametrize(
    "a",
    [
        chain(24),
        chain(40),
        [frozenset("abc"[:k]) for k in (3, 0, 2, 1)] * 6,  # str items
        [frozenset([0.5, 2][:k]) for k in (2, 0, 1)] * 8,  # floats beside ints
    ],
)
def test_frozenset_chain_sorts_take_the_fast_path(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert bubble(list(a)) == slow(list(a))
    assert len(calls) == 1


@pytest.mark.parametrize(
    "a",
    [
        [frozenset({k % 4}) for k in range(24)],  # an antichain: order depends on the sort
        chain(23) + [frozenset({9})],  # one set off the chain
        chain(23) + [_Bag()],  # a frozenset subclass
        chain(23) + [frozenset({NAN})],  # NaN inside a set
        chain(23) + [frozenset({(0,)})],  # a tuple inside a set
        chain(23),  # below TOTAL_CHAIN_MIN
    ],
)
def test_frozenset_non_chains_keep_the_original(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(bubble, a)) == repr(outcome(slow, a))
    assert calls == []


@pytest.mark.parametrize(
    "x, ok",
    [
        ([], True),
        ([frozenset({1, 2}), frozenset(), frozenset({1})], True),
        ([frozenset({1}), frozenset({2})], False),
        ([frozenset({1}), frozenset({1})], True),  # equal sets: still a chain
        ([frozenset({NAN})], False),
        ([_Bag()], False),
        ([frozenset(), set()], False),
    ],
)
def test_frozenset_chain_checker(x, ok):
    ns: dict = {}
    exec(acl.frozenset_chain_source("chk"), ns)  # noqa: S102
    assert ns["chk"](x) is ok


# -- mutable sets: the same inclusion order as frozensets ----------------------
class _Box(set):
    def __lt__(self, other):  # a reversed order: must keep the original
        return set.__gt__(self, other)


def set_chain(n):
    return [set(s) for s in chain(n)]


@pytest.mark.parametrize(
    "a",
    [
        set_chain(24),
        set_chain(40),
        [set("abc"[:k]) for k in (3, 0, 2, 1)] * 6,  # str items
        [set([0.5, 2][:k]) for k in (2, 0, 1)] * 8,  # floats beside ints
    ],
)
def test_set_chain_sorts_take_the_fast_path(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert bubble(list(a)) == slow(list(a))
    assert len(calls) == 1


@pytest.mark.parametrize(
    "a",
    [
        [{k % 4} for k in range(24)],  # an antichain: order depends on the sort
        set_chain(23) + [{9}],  # one set off the chain
        set_chain(23) + [_Box()],  # a set subclass
        set_chain(23) + [frozenset()],  # a frozenset beside sets
        set_chain(23) + [{NAN}],  # NaN inside a set
        set_chain(23),  # below TOTAL_CHAIN_MIN
    ],
)
def test_set_non_chains_keep_the_original(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(bubble, a)) == repr(outcome(slow, a))
    assert calls == []


@pytest.mark.parametrize(
    "x, ok",
    [
        ([{1, 2}, set(), {1}], True),
        ([{1}, {2}], False),
        ([{1}, {1}], True),  # equal sets: still a chain
        ([{NAN}], False),
        ([_Box()], False),
        ([set(), frozenset()], False),  # one kind per list
    ],
)
def test_set_chain_checker(x, ok):
    ns: dict = {}
    exec(acl.frozenset_chain_source("chk"), ns)  # noqa: S102
    assert ns["chk"](x) is ok


def test_set_sort_leaves_the_input_sets_unchanged(tmp_path):
    # the fast path reorders the list, never mutates a set in it
    bubble, _calls = counted(tmp_path)
    a = set_chain(24)
    before = [set(s) for s in a]
    bubble(a)
    assert a == before


def test_spec_verifies_mutable_set_chains():
    _ex, rd = acl.SPECS[SPEC].cases()
    assert any(args[0] and all(type(v) is set for v in args[0]) for args, _out in rd)


def test_control_chain_check_only_in_the_total_guard():
    flat = [("a", {acl.ArgShape.FLAT})]
    total = _int_guard(flat, acl.ItemOrder.TOTAL, chain_check="sets")
    assert "sets(a)" in total
    assert "sets" not in _int_guard(flat, acl.ItemOrder.EXACT_INT, chain_check="sets")


# -- lists of lists: compared item by item like tuples -------------------------
@pytest.mark.parametrize(
    "a",
    [
        [[1], [0], [2], []] * 4,
        [[1, "b"], [0, "c"], [1, "a"], [0]] * 4,  # same kind per position
        [[0.5, 2], [0.5], [-1, True], [1e9, 0]] * 4,
    ],
)
def test_list_sorts_take_the_fast_path(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert bubble([list(r) for r in a]) == slow([list(r) for r in a])
    assert len(calls) == 1


class _Row(list):
    def __lt__(self, other):  # a reversed order: must keep the original
        return list.__gt__(self, other)


@pytest.mark.parametrize(
    "a",
    [
        [[1.0], [NAN], [0.0], [2.0]] * 4,  # NaN inside a list
        [[1], ["a"], [0], ["b"]] * 4,  # number beside str at position 0
        [[[1]], [[0]], [[2]], [[3]]] * 4,  # nested lists
        [_Row([1]), _Row([0]), _Row([2]), _Row([3])] * 4,  # a list subclass
        [[1], (0,), [2], [3]] * 4,  # a tuple beside lists: not comparable
        [[1], [0], [2], []] * 3,  # below TOTAL_TUPLES_MIN
    ],
)
def test_unordered_lists_keep_the_original(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(bubble, a)) == repr(outcome(slow, a))
    assert calls == []


@pytest.mark.parametrize(
    "x, ok",
    [
        ([[], [1, "a"], [0.5]], True),
        ([[1], (0,)], False),  # one container kind for all items
        ([(0,), [1]], False),
        ([_Row([1])], False),
        ([[NAN]], False),
    ],
)
def test_ordered_rows_checker_lists(x, ok):
    ns: dict = {}
    exec(acl.ordered_tuples_source("chk"), ns)  # noqa: S102
    assert ns["chk"](x) is ok


def test_falsification_list_difference_withdraws_the_total_guard():
    slow = acl.load(BUBBLE, "test:bubble")

    def odd_lists(a):
        return sorted(a, reverse=bool(a) and a[0].__class__ is list)

    assert not acl.total_order_holds(slow, odd_lists, acl.SPECS[SPEC], 100_000)


# -- bytes: lexicographic, a total order like str -----------------------------
class _Blob(bytes):
    def __lt__(self, other):  # a reversed order: must keep the original
        return bytes.__gt__(self, other)


@pytest.mark.parametrize(
    "a",
    [
        [b"b", b"", b"a", b"ab"] * 2,
        [b"\xff", b"\x00", b"\x7f\x00", b"\x7f"] * 4,
    ],
)
def test_bytes_sorts_take_the_fast_path(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert bubble(list(a)) == slow(list(a))
    assert len(calls) == 1


@pytest.mark.parametrize(
    "a",
    [
        [b"b", "a", b"c", b""],  # bytes beside str: raises in the original
        [b"b", bytearray(b"a"), b"c", b""],  # a bytearray is mutable: not admitted
        [_Blob(b"a"), _Blob(b"b"), _Blob(b"c"), _Blob(b"")],  # a bytes subclass may reorder
        [b"b", b"a", b"", b"c"],  # below TOTAL_BYTES_MIN: the guard costs more
    ],
)
def test_unordered_bytes_keep_the_original(tmp_path, a):
    bubble, calls = counted(tmp_path)
    slow = acl.load(BUBBLE, "test:bubble")
    assert repr(outcome(bubble, a)) == repr(outcome(slow, a))
    assert calls == []


def test_spec_verifies_bytes_items():
    _ex, rd = acl.SPECS[SPEC].cases()
    assert any(args[0] and all(type(v) is bytes for v in args[0]) for args, _out in rd)


def test_control_bytes_only_in_the_total_guard():
    flat = [("a", {acl.ArgShape.FLAT})]
    assert "bytes" in _int_guard(flat, acl.ItemOrder.TOTAL)
    assert "bytes" not in _int_guard(flat, acl.ItemOrder.EXACT_INT)
