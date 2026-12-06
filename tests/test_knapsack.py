"""Tests for the knapsack problem: best total value of items taken at most once under a weight capacity (weights >= 0)."""

from __future__ import annotations

import argparse
import copy
import time

import pytest

import quadfix.acl as acl

SPEC = "knapsack"
ORACLE = acl.oracle_knapsack
SLOW = "knap_table"
FAST = "knap_row"
SOURCES = [
    (
        (
            "def knapsack(weights, values, capacity):\n"
            "    n = len(weights)\n"
            "    dp = [[0] * (capacity + 1) for _ in range(n + 1)]\n"
            "    for i in range(1, n + 1):\n"
            "        w, v = weights[i - 1], values[i - 1]\n"
            "        for c in range(capacity + 1):\n"
            "            dp[i][c] = dp[i - 1][c]\n"
            "            if w <= c:\n"
            "                dp[i][c] = max(dp[i][c], dp[i - 1][c - w] + v)\n"
            "    return dp[n][capacity]\n"
        ),
        "knapsack",
        ([1, 3, 4, 5], [1, 4, 5, 7], 7),
        9,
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
    (([1, 3, 4, 5], [1, 4, 5, 7], 7), 9),
    (([], [], 5), 0),
    (([2], [3], 1), 0),
    (([0], [5], 0), 5),
    (([1, 1], [5, -2], 1), 5),
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [
    ([], [], 0),
    ([0], [5], 0),
    ([5], [9], 4),
    ([1], [1], 0),
    ([1, 2], [-1, -2], 3),
    ([0, 0, 0], [1, 2, 3], 0),
    ([2, 2], [3, 3], 3),
    ([True, 2], [True, 5], 2),
    ([3], [4, 9], 3),
]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
DECOYS = [("knap_unbounded_decoy", ([1], [1], 2)), ("knap_strict_decoy", ([1], [1], 1))]


@pytest.mark.parametrize("name, args", DECOYS)
def test_decoys_fail_on_their_counterexample(name, args):
    assert not same(call(name, args), ORACLE(*copy.deepcopy(args))), name


# -- adversarial: weights over the capacity, all zero weights, ties, capacity above the total -------------------------------------------------
def adversarial_cases():
    n = 12
    return [
        ([50] * n, [1] * n, 10),
        ([0] * n, list(range(n)), 0),
        ([1] * n, [1] * n, n // 2),
        ([i % 5 for i in range(n)], [i % 7 for i in range(n)], 10**4),
        ([3] * n, [-1] * n, 40),
    ]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the fast path does not take must behave like the scan -------
FALLBACK = [
    ([1.5], [2], 3),
    ([1], [2], -1),
    ([1, 2], [3], 5),
    ([-1], [3], 2),
    ([1], [2.5], 3),
    ([1], [2], 3.0),
    ([1], [2], "3"),
    ([1], [2], 0),
]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- wiring: --run identifies it, measures it, withholds the rewrite -------------------
@pytest.mark.parametrize("source, fn, args, expected", SOURCES)
def test_identified_but_rewrite_withheld(tmp_path, source, fn, args, expected):
    # the table has n * capacity cells either way (pseudo-polynomial): a constant factor, no rewrite
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert "rewrite_skipped" in dyn
    assert not out.exists()


def test_replacement_is_faster_on_a_large_input():
    args = ([1 + i % 7 for i in range(300)], [1 + i % 11 for i in range(300)], 3000)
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
