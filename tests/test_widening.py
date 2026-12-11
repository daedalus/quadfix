"""Rewrites checked against the original on wider item types (str, NaN, tuple, set, list)."""

from __future__ import annotations

import argparse
import math

import quadfix.acl as acl
from quadfix.analysis import INT_GUARD_NOTE, _int_guard, _verify_rewritten, widened_difference
from quadfix.specs import NAN, SPECS, Widening, widen_args, widened_cases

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
    assert widen_args(([2, 0, 1], 3), Widening.TUPLE) == ([(2,), (0,), (1,)], 3)
    assert widen_args(([5],), Widening.LIST) == ([[5]],)


def test_widen_args_leaves_other_arguments():
    # bools (1 == True), nested lists, empty lists and scalars: nothing to widen
    assert widen_args(([True, 0],), Widening.TUPLE) is None
    assert widen_args(([[1]],), Widening.TUPLE) is None
    assert widen_args(([],), Widening.TUPLE) is None
    assert widen_args((5,), Widening.TUPLE) is None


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


def test_widened_cases_empty_for_a_scalar_spec():
    assert widened_cases(SPECS["gcd"]) == []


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
    guard = _int_guard(["a", "b"])
    assert eval(guard, {}, {"a": [1, True], "b": []})
    assert not eval(guard, {}, {"a": [1, 2.0], "b": []})
    assert not eval(guard, {}, {"a": (1,), "b": []})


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
