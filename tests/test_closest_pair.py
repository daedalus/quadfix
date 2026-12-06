"""Tests for the closest_pair problem: smallest |a[i] - a[j]| over i < j, inf without a pair."""

from __future__ import annotations

import argparse
import copy
import time

import pytest

import quadfix.acl as acl

SPEC = "closest_pair"
ORACLE = acl.oracle_closest_pair
SLOW = "closest_inf_pairs"
FAST = "closest_inf_sorted"
SOURCES = [
    (
        (
            "def closest(a):\n"
            "    n = len(a)\n"
            '    best = float("inf")\n'
            "    for i in range(n):\n"
            "        for j in range(i + 1, n):\n"
            "            best = min(best, abs(a[i] - a[j]))\n"
            "    return best\n"
        ),
        "closest",
        ([4, 9, 1, 8],),
        1,
    ),
]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def call(name, args):
    return lib(name)(*copy.deepcopy(args))


def same(got, want):
    # repr, so NaN equals NaN and 1 differs from True
    return repr(got) == repr(want)


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition -------------------------------------
HAND = [
    (([],), float("inf")),
    (([5],), float("inf")),
    (([4, 9, 1, 8],), 1),
    (([3, 3],), 0),
    (([-5, 5, -4],), 1),
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [
    ([],),
    ([1],),
    ([2, 2],),
    ([True, 1],),
    ([0.5, 0.25],),
    ([-5, 5, -5],),
    ([100000000000000000000, 1, 100000000000000000003],),
]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
DECOYS = [("closest_inf_order_decoy", ([-1, 0, -1],)), ("closest_inf_zero_decoy", ([],))]


@pytest.mark.parametrize("name, args", DECOYS)
def test_decoys_fail_on_their_counterexample(name, args):
    assert not same(call(name, args), ORACLE(*copy.deepcopy(args))), name


# -- adversarial: sorted, reversed, all equal, a duplicate hidden far apart -------------------------------------------------
def adversarial_cases():
    n = 65
    return [
        (list(range(n)),),
        (list(range(n, 0, -1)),),
        ([7] * n,),
        (list(range(0, 3 * n, 3)) + [3 * n // 2 + 1],),
        ([i * i for i in range(n)],),
    ]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the fast path does not take must behave like the scan -------
FALLBACK = [
    ([float("nan"), 1.0],),
    ([float("inf"), float("inf")],),
    ([0.1, 0.3, 0.2],),
    ([1, 2.5, True],),
]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- wiring: --run identifies it, measures it, rewrites it -------------------
@pytest.mark.parametrize("source, fn, args, expected", SOURCES)
def test_run_identifies_and_rewrites(tmp_path, source, fn, args, expected):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert same(namespace[fn](*copy.deepcopy(args)), expected)


def test_replacement_is_faster_on_a_large_input():
    args = (list(range(0, 6000, 2)),)
    expected = call(SLOW, args)
    assert same(call(FAST, args), expected)
    t_slow = t_fast = float("inf")
    for _ in range(3):  # interleaved min-of-N: a loss within noise is not slower
        t0 = time.perf_counter()
        call(SLOW, args)
        t_slow = min(t_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        call(FAST, args)
        t_fast = min(t_fast, time.perf_counter() - t0)
    assert t_fast < t_slow
