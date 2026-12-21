"""Rewrites checked against the original on wider item types (str, NaN, tuple, set, list),
in flat int lists, nested int lists and bytes."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl
from quadfix.analysis import (
    INT_GUARD_NOTE,
    Nodes,
    _int_guard,
    _verify_rewritten,
    int_tree_source,
    widened_difference,
)
from quadfix.specs import (
    NAN,
    SPECS,
    ArgShape,
    Widening,
    oracle_count_each,
    widen_args,
    widened_cases,
    widened_positions,
    widened_shapes,
)

BUDGET = 1_000_000


def _nearest_reference(a):
    # nearest strictly smaller to the left, written from the definition
    out = []
    for i in range(len(a)):
        r = -1
        for j in range(i):
            if a[j] < a[i]:
                r = j
        out.append(r)
    return out


def _library(name):
    src = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, name)


def test_widen_args_maps_flat_int_lists_only():
    assert widen_args(([2, 0, 1], "k"), Widening.TUPLE) == ([(2,), (0,), (1,)], "k")
    assert widen_args(([5],), Widening.LIST) == ([[5]],)


def test_widen_args_leaves_other_arguments():
    # bools (1 == True), floats, empty containers, mixed nesting and
    # ints outside the str map's range: nothing to widen
    assert widen_args(([True, 0],), Widening.TUPLE) is None
    assert widen_args(([],), Widening.TUPLE) is None
    assert widen_args(([[]],), Widening.TUPLE) is None
    assert widen_args(([[[]]],), Widening.TUPLE) is None
    assert widen_args(([1, [2, [True]]],), Widening.TUPLE) is None
    assert widen_args(([1, ["a"]],), Widening.TUPLE) is None
    assert widen_args(([[1, True]],), Widening.TUPLE) is None
    assert widen_args((b"",), Widening.TUPLE) is None
    assert widen_args((True, 0.5), Widening.TUPLE) is None
    assert widen_args((10**20,), Widening.TUPLE) is None


def test_widen_args_maps_scalars():
    # a scalar int is mapped alone, the list beside it item by item
    assert widen_args(([2, 0], 3), Widening.TUPLE) == ([(2,), (0,)], (3,))
    ((nan,), (three,)) = widen_args((0,), Widening.NAN), widen_args((3,), Widening.NAN)
    assert math.isnan(nan) and three == 3.0 and type(three) is float


def test_widen_args_maps_nested_int_lists():
    # rows keep their shape, empty rows included
    assert widen_args(([[2, 0], [], [1]],), Widening.TUPLE) == ([[(2,), (0,)], [], [(1,)]],)
    assert widen_args(([[5]], 0.5), Widening.LIST) == ([[[5]]], 0.5)


def test_widen_args_maps_trees():
    # any depth, levels mixing ints and lists: every int leaf mapped, structure kept
    assert widen_args(([1, [2, [0]]],), Widening.TUPLE) == ([(1,), [(2,), [(0,)]]],)
    assert widen_args(([[1], 2],), Widening.LIST) == ([[[1]], [2]],)
    assert widen_args(([[[3]]],), Widening.TUPLE) == ([[[(3,)]]],)


def test_widen_args_maps_tuple_trees():
    # tuples stay tuples, lists stay lists, every int leaf mapped
    assert widen_args(([(1, 2), (0, 3)],), Widening.TUPLE) == ([((1,), (2,)), ((0,), (3,))],)
    assert widen_args(([1, (2, [0])],), Widening.LIST) == ([[1], ([2], [[0]])],)
    zero = widen_args((0,), Widening.STR)[0]
    assert widen_args(([((1, 0),)],), Widening.STR)[0][0][0][1] == zero


def test_widen_args_leaves_other_tuple_arguments():
    # a top-level tuple, a float or bool leaf, or no int at all: nothing to widen
    assert widen_args((((1, 2),),), Widening.TUPLE) is None
    assert widen_args(([(1, 2.0)],), Widening.TUPLE) is None
    assert widen_args(([(True,)],), Widening.TUPLE) is None
    assert widen_args(([()],), Widening.TUPLE) is None


def test_widen_args_maps_ints_mixed_with_strings():
    # the ints are mapped, the strings stay: [1, "a", 0] -> [(1,), "a", (0,)]
    assert widen_args(([1, "a", 0],), Widening.TUPLE) == ([(1,), "a", (0,)],)
    assert widen_args(([1, "a"],), Widening.LIST) == ([[1], "a"],)
    (out,) = widen_args((["a", 0],), Widening.STR)
    assert out[0] == "a" and out[1] == widen_args((0,), Widening.STR)[0]


def test_widen_args_leaves_other_str_mixes():
    # strings only, a bool or huge int beside them: nothing to widen
    assert widen_args((["a", "b"],), Widening.TUPLE) is None
    assert widen_args(([True, "a"],), Widening.TUPLE) is None
    assert widen_args(([10**30, "a"],), Widening.TUPLE) is None
    assert widen_args(([1, _Text("a")],), Widening.TUPLE) is None


class _Text(str):
    # a str subclass can override == and hash: not a plain string
    def __eq__(self, other):
        return True

    __hash__ = str.__hash__


def test_widen_args_maps_ints_mixed_with_floats():
    # the ints are mapped, the floats stay: [1, 0.5, NAN] -> [(1,), 0.5, NAN]
    (out,) = widen_args(([1, 0.5, NAN],), Widening.TUPLE)
    assert out[:2] == [(1,), 0.5] and out[2] is NAN
    assert widen_args(([0.5, 2],), Widening.LIST) == ([0.5, [2]],)
    (out,) = widen_args(([-1.5, 0],), Widening.STR)
    assert out[0] == -1.5 and out[1] == widen_args((0,), Widening.STR)[0]


def test_widen_args_leaves_other_float_mixes():
    # floats only, a bool, float subclass or huge int beside them: nothing to widen
    assert widen_args(([0.5, NAN],), Widening.TUPLE) is None
    assert widen_args(([True, 0.5],), Widening.TUPLE) is None
    assert widen_args(([1, _Real(0.5)],), Widening.TUPLE) is None
    assert widen_args(([10**30, 0.5],), Widening.TUPLE) is None


def test_widen_args_maps_ints_mixed_with_strings_and_floats():
    # the ints are mapped, strings and floats stay: [1, "a", 0.5] -> [(1,), "a", 0.5]
    assert widen_args(([1, "a", 0.5],), Widening.TUPLE) == ([(1,), "a", 0.5],)
    (out,) = widen_args((["a", NAN, 0],), Widening.LIST)
    assert out[0] == "a" and out[1] is NAN and out[2] == [0]


def test_widen_args_leaves_other_three_way_mixes():
    # no int, a bool, a subclass or a huge int beside strings and floats: nothing to widen
    assert widen_args((["a", 0.5],), Widening.TUPLE) is None
    assert widen_args(([True, "a", 0.5],), Widening.TUPLE) is None
    assert widen_args(([1, "a", _Real(0.5)],), Widening.TUPLE) is None
    assert widen_args(([1, _Text("a"), 0.5],), Widening.TUPLE) is None
    assert widen_args(([10**30, "a", 0.5],), Widening.TUPLE) is None


class _Real(float):
    # a float subclass can override == and hash: not a plain float
    def __eq__(self, other):
        return True

    __hash__ = float.__hash__


def test_widen_args_deep_tuple_tree_without_recursion_limit():
    deep = (0,)
    for _ in range(5000):
        deep = (deep,)
    (out,) = widen_args(([deep],), Widening.TUPLE)
    out = out[0]
    for _ in range(5000):
        assert type(out) is tuple
        out = out[0]
    assert out == ((0,),)


def test_widen_args_deep_tree_without_recursion_limit():
    deep = [0]
    for _ in range(5000):
        deep = [deep]
    (out,) = widen_args((deep,), Widening.TUPLE)
    for _ in range(5000):
        out = out[0]
    assert out == [(0,)]


def test_widen_args_maps_bytes():
    # str: the same text as a str; other kinds: a list of the mapped byte values
    assert widen_args((b"\x02\x00",), Widening.STR) == ("\x02\x00",)
    assert widen_args((b"\x02\x00",), Widening.TUPLE) == ([(2,), (0,)],)
    (out,) = widen_args((b"\x00\x03",), Widening.NAN)
    assert math.isnan(out[0]) and out[1] == 3.0


def test_widened_shapes_report_shapes():
    assert widened_shapes(SPECS["nearest"]) == {0: {ArgShape.FLAT}}
    assert widened_positions(SPECS["nearest"]) == [0]
    assert ArgShape.NESTED in widened_shapes(SPECS["minimum_cost_path"])[0]
    assert ArgShape.BYTES in widened_shapes(SPECS["hamming_distance"])[0]
    assert widened_shapes(SPECS["window"]) == {0: {ArgShape.FLAT}, 1: {ArgShape.SCALAR}}
    assert widened_shapes(SPECS["gcd"]) == {0: {ArgShape.SCALAR}, 1: {ArgShape.SCALAR}}
    assert ArgShape.TREE in widened_shapes(SPECS["minimax"])[0]
    assert ArgShape.TUPLE_TREE in widened_shapes(SPECS["expectiminimax"])[0]
    assert widened_shapes(SPECS["convex_hull"]) == {0: {ArgShape.TUPLE_ROWS}}
    assert ArgShape.INT_STR in widened_shapes(SPECS["count_each"])[0]
    assert ArgShape.INT_FLOAT in widened_shapes(SPECS["count_each"])[0]
    assert ArgShape.INT_STR_FLOAT in widened_shapes(SPECS["count_each"])[0]
    assert widened_shapes(SPECS["min_pair_diff"]) == {0: {ArgShape.FLAT, ArgShape.INT_FLOAT}}


def test_widen_str_keeps_order_and_equality():
    values = [-7, -1, 0, 0, 3, 10**6]
    (out,) = widen_args((values,), Widening.STR)
    assert all(type(s) is str for s in out)
    for x, sx in zip(values, out, strict=True):
        for y, sy in zip(values, out, strict=True):
            assert (x < y) == (sx < sy) and (x == y) == (sx == sy)


def test_widen_nan_replaces_zero():
    (out,) = widen_args(([0, 2, -1],), Widening.NAN)
    assert math.isnan(out[0])
    assert out[1:] == [2.0, -1.0] and all(type(x) is float for x in out)


def test_widened_cases_cover_every_kind_for_a_list_spec():
    assert {kind for kind, _args in widened_cases(SPECS["nearest"])} == set(Widening)


def test_widened_cases_cover_nested_and_bytes_specs():
    for spec in ("minimum_cost_path", "hamming_distance"):
        assert {kind for kind, _args in widened_cases(SPECS[spec])} == set(Widening), spec


def test_widened_cases_cover_every_kind_for_a_text_spec():
    assert {kind for kind, _args in widened_cases(SPECS["longest_palindrome"])} == set(Widening)


def test_widen_args_maps_text_to_other_sequences():
    assert widen_args(("ba",), Widening.STR) == (["b", "a"],)
    assert widen_args(("ba", 2), Widening.TUPLE) == ([(98,), (97,)], (2,))
    assert widen_args(("", "a"), Widening.LIST) == ([], [[97]])


def test_widen_args_leaves_text_beside_a_container():
    # a field name or an item to remove, not a sequence
    assert widen_args(([5], "k"), Widening.LIST) == ([[5]], "k")
    assert widened_shapes(SPECS["suffix_array"]) == {0: {ArgShape.TEXT}}
    assert ArgShape.TEXT not in widened_shapes(SPECS["remove_all"])[1]
    assert widened_shapes(SPECS["sort_by_key"]) == {0: {ArgShape.KEYED_ROWS}}


def test_control_reference_against_itself():
    # rule 19: identical functions must agree on every widened case
    cex, kind, checked = widened_difference(
        _nearest_reference, _nearest_reference, SPECS["nearest"], BUDGET
    )
    assert cex is None and kind is None
    assert checked >= len(Widening)


def test_falsification_stack_differs_on_partial_order():
    # nearest_stack equals the reference on every int list, not on NaN or sets
    cex, kind, _checked = widened_difference(
        _nearest_reference, _library("nearest_stack"), SPECS["nearest"], BUDGET
    )
    assert cex is not None
    assert kind in (Widening.NAN, Widening.SET)


def test_guarded_rewrite_passes():
    cex, _kind, _checked = widened_difference(
        _nearest_reference, _library("nearest_guarded"), SPECS["nearest"], BUDGET
    )
    assert cex is None


def test_adversarial_int_only_original_raising_alike():
    # both sides raise TypeError on str, tuple, set and list items: same behaviour
    def original(a):
        return [x + 1 for x in a]

    def rewrite(a):
        return list(map(lambda x: x + 1, a))

    cex, _kind, _checked = widened_difference(original, rewrite, SPECS["nearest"], BUDGET)
    assert cex is None


def test_adversarial_different_exception_is_a_difference():
    def original(a):
        return [x + 1 for x in a]

    def rewrite(a):
        if any(type(x) is not int for x in a):
            raise ValueError("ints only")
        return [x + 1 for x in a]

    cex, kind, _checked = widened_difference(original, rewrite, SPECS["nearest"], BUDGET)
    assert cex is not None and kind is not None


def test_verify_rewritten_rejects_a_widened_difference():
    # wiring: the rewrite row fails, so _withhold_failed keeps the original
    opts = argparse.Namespace(sizes=[50, 100], budget=BUDGET, prove=None)
    stack = _library("nearest_stack")
    entry = _verify_rewritten(stack, "f", "nearest", "test", _nearest_reference, opts)
    assert not entry["verified"]
    assert "items" in entry["counterexample"]


GE_SCAN = """
def previous_lower(a):
    out = []
    for i in range(len(a)):
        j = i - 1
        while j >= 0 and a[j] >= a[i]:
            j -= 1
        out.append(j)
    return out
"""

GE_ONE_LINE = """
def previous_lower(a): return [next((j for j in range(i - 1, -1, -1) if not a[j] >= a[i]), -1) for i in range(len(a))]
"""


def _rewrite(tmp_path, src):
    path = tmp_path / "prog.py"
    path.write_text(src)
    out = tmp_path / "out.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000],
        budget=3_000_000,
        prove=None,
        prove_timeout=60.0,
    )
    return acl.analyze_program(str(path), src, opts), out


def _ge_reference(a):
    # the >= scan, written independently: answers the first j going left with not a[j] >= a[i]
    return [next((j for j in range(i - 1, -1, -1) if not a[j] >= a[i]), -1) for i in range(len(a))]


def test_int_guard_text():
    guard = _int_guard([("a", {ArgShape.FLAT}), ("b", {ArgShape.FLAT})])
    assert eval(guard, {}, {"a": [1, True], "b": []})
    assert not eval(guard, {}, {"a": [1, 2.0], "b": []})
    assert not eval(guard, {}, {"a": (1,), "b": []})


def test_int_guard_text_nested_and_bytes():
    guard = _int_guard([("m", {ArgShape.NESTED}), ("s", {ArgShape.BYTES, ArgShape.FLAT})])
    assert eval(guard, {}, {"m": [[1], [], [True]], "s": b"ab"})
    assert eval(guard, {}, {"m": [], "s": [1]})
    assert not eval(guard, {}, {"m": [[1.0]], "s": b"ab"})
    assert not eval(guard, {}, {"m": [(1,)], "s": b"ab"})
    assert not eval(guard, {}, {"m": [[1]], "s": "ab"})


def test_int_guard_text_scalar():
    guard = _int_guard([("k", {ArgShape.SCALAR})])
    assert eval(guard, {}, {"k": 3}) and eval(guard, {}, {"k": True})
    assert not eval(guard, {}, {"k": 3.0}) and not eval(guard, {}, {"k": "3"})


GCD_SUBTRACT = """
def gcd_subtract(a, b):
    while a != b:
        if a > b:
            a -= b
        else:
            b -= a
    return a
"""
# Euclid by subtraction, from the definition: never ends on unequal sets.
# Loaded like a --run target, so the line budget (not the wall clock) stops it.
_gcd_reference = acl.load(GCD_SUBTRACT, "gcd_subtract")


def test_control_stalling_reference_against_itself():
    # both sides over budget on sets: skipped, not a difference and not counted
    cex, kind, checked = widened_difference(_gcd_reference, _gcd_reference, SPECS["gcd"], BUDGET)
    assert cex is None and kind is None
    assert checked >= 1


def test_adversarial_one_side_stall_is_a_difference():
    # the rewrite answers where the original never finishes: inconclusive, so a difference
    def set_shortcut(a, b):
        if type(a) is frozenset:
            return a
        return _gcd_reference(a, b)

    cex, kind, _checked = widened_difference(_gcd_reference, set_shortcut, SPECS["gcd"], BUDGET)
    assert kind is Widening.SET
    assert "exceeded the budget" in cex.note


def test_falsification_scalar_closed_form_differs_on_float():
    # range(n) rejects a float n; the closed form computes with it
    def pair_scan(n):
        return sum(1 for j in range(n) for _k in range(j + 1))

    def closed(n):
        return n * (n + 1) // 2 if n > 0 else 0

    control, _kind, _n = widened_difference(pair_scan, pair_scan, SPECS["tri_pairs"], BUDGET)
    assert control is None
    cex, kind, _checked = widened_difference(pair_scan, closed, SPECS["tri_pairs"], BUDGET)
    assert cex is not None and kind is not None


def _tree_guard(value) -> bool:
    namespace: dict = {}
    exec(int_tree_source("chk"), namespace)  # noqa: S102
    guard = _int_guard([("t", {ArgShape.TREE})], tree_check="chk")
    return eval(guard, namespace, {"t": value})


def _tuple_tree_guard(value) -> bool:
    namespace: dict = {}
    exec(int_tree_source("tchk", Nodes.LISTS_AND_TUPLES), namespace)  # noqa: S102
    guard = _int_guard([("t", {ArgShape.TUPLE_TREE})], tuple_tree_check="tchk")
    return eval(guard, namespace, {"t": value})


def _tuple_rows_guard(value) -> bool:
    return eval(_int_guard([("t", {ArgShape.TUPLE_ROWS})]), {}, {"t": value})


def test_int_guard_text_tuple_rows():
    assert _tuple_rows_guard([(1, 2), 3, (True,), ()])
    assert not _tuple_rows_guard([((0,), (0,))])
    assert not _tuple_rows_guard([(1, [2])])
    assert not _tuple_rows_guard([(1, 2.0)])
    assert not _tuple_rows_guard(((1, 2),))


def _int_str_guard(value) -> bool:
    return eval(_int_guard([("t", {ArgShape.INT_STR})]), {}, {"t": value})


def test_int_guard_text_int_str():
    assert _int_str_guard([1, "a", True, ""])
    assert _int_str_guard([])
    assert not _int_str_guard([1, "a", 2.0])
    assert not _int_str_guard([(1,), "a"])
    assert not _int_str_guard((1, "a"))
    assert not _int_str_guard([1, _Text("a")])


def _int_float_guard(value) -> bool:
    return eval(_int_guard([("t", {ArgShape.INT_FLOAT})]), {}, {"t": value})


def test_int_guard_text_int_float():
    assert _int_float_guard([1, 0.5, True, NAN])
    assert _int_float_guard([])
    assert not _int_float_guard([1, 0.5, "a"])
    assert not _int_float_guard([(1,), 0.5])
    assert not _int_float_guard((1, 0.5))
    assert not _int_float_guard([1, _Real(0.5)])


def _int_str_float_guard(value) -> bool:
    return eval(_int_guard([("t", {ArgShape.INT_STR_FLOAT})]), {}, {"t": value})


def test_int_guard_text_int_str_float():
    assert _int_str_float_guard([1, "a", 0.5, True, NAN])
    assert _int_str_float_guard([])
    assert not _int_str_float_guard([1, "a", 0.5, (1,)])
    assert not _int_str_float_guard((1, "a", 0.5))
    assert not _int_str_float_guard([1, _Text("a"), 0.5])
    assert not _int_str_float_guard([1, "a", _Real(0.5)])


def test_int_guard_text_tuple_tree():
    assert _tuple_tree_guard([(1, [2, (True,)]), 3])
    assert _tuple_tree_guard([[1, 2]])
    assert not _tuple_tree_guard([(1, 2.0)])
    assert not _tuple_tree_guard(((1, 2),))


def test_tuple_tree_guard_refuses_a_cycle_through_a_tuple():
    inner = [1]
    inner.append((inner,))
    assert not _tuple_tree_guard([inner])


def test_list_tree_guard_still_refuses_tuples():
    # a list-only tree checker must not accept what only tuple trees verified
    assert not _tree_guard([(1, 2)])


def test_int_guard_text_tree():
    assert _tree_guard([1, [2, [True]], []])
    assert not _tree_guard([1, [2.0]])
    assert not _tree_guard([1, [(2,)]])
    assert not _tree_guard(3)


def test_tree_guard_refuses_a_cyclic_list():
    # a list containing itself is not an int tree: the original runs, nothing hangs
    loop = [1]
    loop.append(loop)
    assert not _tree_guard(loop)


def test_tree_guard_deep_without_recursion_limit():
    deep = [0]
    for _ in range(5000):
        deep = [deep]
    assert _tree_guard(deep)


def test_tree_guard_shared_sublist_is_not_a_cycle():
    shared = [1, 2]
    assert _tree_guard([shared, shared])


def _hamming_reference(a, b):
    # positions where a and b differ, written from the definition
    return sum(1 for i in range(min(len(a), len(b))) if a[i] != b[i]) + abs(len(a) - len(b))


def test_control_bytes_reference_against_itself():
    cex, _kind, checked = widened_difference(
        _hamming_reference, _hamming_reference, SPECS["hamming_distance"], BUDGET
    )
    assert cex is None and checked >= len(Widening)


def test_falsification_bytes_only_rewrite_differs_on_str():
    # bytes.hex exists on bytes only: the str and list forms raise AttributeError
    def hex_rewrite(a, b):
        a.hex()
        return _hamming_reference(a, b)

    cex, kind, _checked = widened_difference(
        _hamming_reference, hex_rewrite, SPECS["hamming_distance"], BUDGET
    )
    assert cex is not None and kind is not None


def _min_path_reference(m):
    # cheapest right/down path, top-left to bottom-right, endpoints counted
    rows, cols = len(m), len(m[0])
    best = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for j in range(cols):
            prev = [best[i - 1][j]] if i else []
            prev += [best[i][j - 1]] if j else []
            best[i][j] = m[i][j] + (min(prev) if prev else 0)
    return best[-1][-1]


def test_adversarial_nested_rewrite_raising_differently():
    # same answer on ints; a ValueError where the original raises TypeError
    def strict_rewrite(m):
        if any(type(v) is not int for row in m for v in row):
            raise ValueError("ints only")
        return _min_path_reference(m)

    control, _kind, _n = widened_difference(
        _min_path_reference, _min_path_reference, SPECS["minimum_cost_path"], BUDGET
    )
    assert control is None
    cex, kind, _checked = widened_difference(
        _min_path_reference, strict_rewrite, SPECS["minimum_cost_path"], BUDGET
    )
    assert cex is not None and kind is not None


def test_guarded_rewrite_keeps_the_original_on_nan(tmp_path):
    report, out = _rewrite(tmp_path, GE_SCAN)
    (row,) = report["rewrites"]
    assert row["applied"] and row["verified"]
    assert row["origin"].endswith(INT_GUARD_NOTE)
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)
    fn = namespace["previous_lower"]

    # control first (rule 19), then the rewrite against the independent reference
    cases = [[1.0, NAN], [NAN, 2.0, 1.0], [{1}, {2}, {1, 2}], ["b", "a"], [3, 1, 2], []]
    for case in cases:
        assert acl.run_safe(_ge_reference, (case,)) == acl.run_safe(_ge_reference, (case,))
    for case in cases:
        assert repr(acl.run_safe(fn, (case,))) == repr(acl.run_safe(_ge_reference, (case,)))


def test_falsification_guard_takes_the_fast_path_on_ints(tmp_path):
    # a guard that never held would keep the quadratic body: growth must be linear
    report, _out = _rewrite(tmp_path, GE_SCAN)
    (row,) = report["rewrites"]
    assert row["growth"]["slope"] < 1.5


def test_adversarial_one_line_function_is_refused(tmp_path):
    report, out = _rewrite(tmp_path, GE_ONE_LINE)
    (fn,) = report["functions"]
    assert "int guard" in fn["dynamic"]["rewrite_refused"]
    assert report["rewrites"] == []


def _source(name):
    return next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == name)


def _guarded_pair(tmp_path, impl):
    # (original, rewritten) for a slow library impl used as the user's program
    src = _source(impl)
    report, out = _rewrite(tmp_path, src)
    (row,) = report["rewrites"]
    assert row["applied"] and row["verified"]
    assert row["origin"].endswith(INT_GUARD_NOTE)
    original, rewritten = {}, {}
    exec(compile(src, "orig.py", "exec"), original)
    exec(compile(out.read_text(), str(out), "exec"), rewritten)
    return original[impl], rewritten[impl]


def test_bytes_guard_keeps_the_original_on_other_types(tmp_path):
    original, rewritten = _guarded_pair(tmp_path, "ascii_scan")
    cases = [b"abc", b"\x80", b"", "abc", [NAN], [1, 200], (1,)]
    for case in cases:  # control first (rule 19)
        assert acl.run_safe(original, (case,)) == acl.run_safe(original, (case,))
    for case in cases:
        assert acl.run_safe(rewritten, (case,)) == acl.run_safe(original, (case,)), case


def test_nested_guard_keeps_the_original_on_nan(tmp_path):
    original, rewritten = _guarded_pair(tmp_path, "intervals_pairwise")
    cases = [[[NAN, 1.0], [1.0, 1.0]], [[1, 3], [2, 4]], [[0.5, 1.0], [1.0, 2.0]], [], [[1, 1]]]
    for case in cases:  # control first (rule 19)
        assert repr(acl.run_safe(original, (case,))) == repr(acl.run_safe(original, (case,)))
    for case in cases:
        assert repr(acl.run_safe(rewritten, (case,))) == repr(acl.run_safe(original, (case,)))


def test_scalar_guard_keeps_the_original_on_float(tmp_path):
    original, rewritten = _guarded_pair(tmp_path, "tri_pairs_scan")
    cases = [5, 0, -2, True, 3.0, float("nan"), "3"]
    for case in cases:  # control first (rule 19)
        assert acl.run_safe(original, (case,)) == acl.run_safe(original, (case,))
    for case in cases:
        assert acl.run_safe(rewritten, (case,)) == acl.run_safe(original, (case,)), case


def test_tree_guard_keeps_the_original_on_float_leaves(tmp_path):
    original, rewritten = _guarded_pair(tmp_path, "minimax_plain")
    namespace: dict = {}
    exec(compile((tmp_path / "out.py").read_text(), "out", "exec"), namespace)  # noqa: S102
    assert any(name.endswith("_int_tree") for name in namespace)
    cases = [[1, [2, [3, 0]]], [[1.0, [NAN]], 2], [[frozenset(), [1]]], [3, [2, [1, [0]]]], 5]
    for case in cases:  # control first (rule 19)
        assert repr(acl.run_safe(original, (case,))) == repr(acl.run_safe(original, (case,)))
    for case in cases:
        assert repr(acl.run_safe(rewritten, (case,))) == repr(acl.run_safe(original, (case,)))


def test_tuple_tree_guard_keeps_the_original_on_float_leaves(tmp_path):
    original, rewritten = _guarded_pair(tmp_path, "expectiminimax_plain")
    namespace: dict = {}
    exec(compile((tmp_path / "out.py").read_text(), "out", "exec"), namespace)  # noqa: S102
    assert any(name.endswith("_int_tuple_tree") for name in namespace)
    # leaves stay in the spec's -3..3 domain: the int path is only claimed there
    cases = [[((1, 0),)], [((1, 2.5), (1, NAN))], [((2, 3), (1, [-1, 2]))], [3, [((1, -2),)]], 2]
    for case in cases:  # control first (rule 19)
        assert repr(acl.run_safe(original, (case,))) == repr(acl.run_safe(original, (case,)))
    for case in cases:
        assert repr(acl.run_safe(rewritten, (case,))) == repr(acl.run_safe(original, (case,)))


def test_regression_tuple_rows_guard_rejects_deeper_tuples(tmp_path):
    # a tree guard let [((0,), (0,))] reach pareto_sweep, which raises: rewrite withheld
    original, rewritten = _guarded_pair(tmp_path, "pareto_pairs")
    cases = [[(1, 2), (2, 1), (0, 0)], [((0,), (0,))], [("1", "2")], [(NAN, 1.0)], [(1, [2])]]
    for case in cases:  # control first (rule 19)
        assert repr(acl.run_safe(original, (case,))) == repr(acl.run_safe(original, (case,)))
    for case in cases:
        assert repr(acl.run_safe(rewritten, (case,))) == repr(acl.run_safe(original, (case,)))


def _hull_reference(points):
    # any deterministic function of the points serves as the control side
    return sorted(set(points))


def test_falsification_tuple_rewrite_differs_on_str_leaves():
    # int() of every coordinate: equal on ints, a ValueError on the str leaves
    def int_coords(points):
        return _hull_reference([(int(x), int(y)) for x, y in points])

    control, _kind, _n = widened_difference(
        _hull_reference, _hull_reference, SPECS["convex_hull"], BUDGET
    )
    assert control is None
    cex, kind, _checked = widened_difference(
        _hull_reference, int_coords, SPECS["convex_hull"], BUDGET
    )
    assert cex is not None and kind is not None


def test_falsification_mixed_rewrite_differs_beside_strings():
    # wrong only where a widened int item sits beside a string
    def str_blind(a):
        if any(type(v) is str for v in a) and any(type(v) is tuple for v in a):
            return [1] * len(a)
        return oracle_count_each(a)

    spec = SPECS["count_each"]
    control, _kind, _n = widened_difference(oracle_count_each, oracle_count_each, spec, BUDGET)
    assert control is None
    cex, kind, _checked = widened_difference(oracle_count_each, str_blind, spec, BUDGET)
    assert kind is Widening.TUPLE
    assert any(type(v) is str for v in cex.args[0])


def test_falsification_mixed_rewrite_differs_beside_floats():
    # wrong only where a widened int item sits beside a float
    def float_blind(a):
        if any(type(v) is float for v in a) and any(type(v) is tuple for v in a):
            return [1] * len(a)
        return oracle_count_each(a)

    spec = SPECS["count_each"]
    control, _kind, _n = widened_difference(oracle_count_each, oracle_count_each, spec, BUDGET)
    assert control is None
    cex, kind, _checked = widened_difference(oracle_count_each, float_blind, spec, BUDGET)
    assert kind is Widening.TUPLE
    assert any(type(v) is float for v in cex.args[0])


def test_falsification_mixed_rewrite_differs_beside_strings_and_floats():
    # wrong only where a widened int item sits beside both a string and a float
    def three_way_blind(a):
        kinds = {type(v) for v in a}
        if {str, float, tuple} <= kinds:
            return [1] * len(a)
        return oracle_count_each(a)

    spec = SPECS["count_each"]
    control, _kind, _n = widened_difference(oracle_count_each, oracle_count_each, spec, BUDGET)
    assert control is None
    cex, kind, _checked = widened_difference(oracle_count_each, three_way_blind, spec, BUDGET)
    assert kind is Widening.TUPLE
    assert {str, float} <= {type(v) for v in cex.args[0]}


# -- text arguments ------------------------------------------------------------
SUFFIXES = """
def suffixes(s):
    sa = []
    for i in range(len(s)):
        j = len(sa)
        while j > 0 and s[sa[j - 1] :] > s[i:]:
            j -= 1
        sa.insert(j, i)
    return sa
"""
BRACKETS = """
def balanced(s):
    while "()" in s or "[]" in s or "{}" in s:
        s = s.replace("()", "").replace("[]", "").replace("{}", "")
    return s == ""
"""
# a sequence of anything but str, for each: the original's answer must survive
NOT_TEXT = [[1, 0, 1, 0], ["b", "a", "b"], b"baba", (2, 1), [], [0.5, 0.25]]


@pytest.mark.parametrize("src,spec", [(SUFFIXES, "suffix_array"), (BRACKETS, "valid_parentheses")])
def test_regression_text_rewrite_changed_other_sequences(tmp_path, src, spec):
    # suffix_array_doubling calls ord(): the rewrite raised TypeError on [1, 0, 1, 0]
    report, out = _rewrite(tmp_path, src)
    (row,) = [f["dynamic"] for f in report["functions"]]
    assert row["identified_as"] == spec
    old = acl.load(src, "original")
    namespace = {}
    exec(out.read_text(), namespace)  # noqa: S102 - our own rewrite
    new = namespace[old.__name__]
    for x in NOT_TEXT:
        want = acl.run_safe(old, (x,))
        assert acl.run_safe(old, (x,)) == want  # control: the original against itself
        assert acl.run_safe(new, (x,)) == want, x
    # the replacement still runs on text
    assert ".__class__ is str" in out.read_text()
    assert new("([])") == old("([])")


def test_falsification_agreeing_text_rewrite_stays_unguarded():
    # slices and comparisons only: the same on every sequence, so no difference
    fn = acl.load(SUFFIXES, "suffixes")
    cex, _kind, checked = widened_difference(fn, fn, SPECS["suffix_array"], BUDGET)
    assert cex is None and checked >= len(Widening)


def test_int_guard_text_str():
    guard = _int_guard([("s", {ArgShape.TEXT})])
    assert eval(guard, {}, {"s": "ab"}) and eval(guard, {}, {"s": ""})

    class Sub(str):
        pass  # adversarial: a subclass may redefine `<`

    assert not any(eval(guard, {}, {"s": x}) for x in (Sub("a"), b"a", ["a"], ("a",), None))
