"""Tests for the coprime_pairs problem: every pair 1 <= i < j <= n with no common divisor above 1, by i then j."""

from __future__ import annotations

import argparse
import copy
import time

import pytest

import quadfix.acl as acl
from quadfix import analysis

SPEC = "coprime_pairs"
ORACLE = acl.oracle_coprime_pairs
SLOW = "coprime_gcd"
FAST = "coprime_sieve"
SOURCES = [
    (
        (
            "from math import gcd\n"
            "\n"
            "\n"
            "def coprime_pairs(n):\n"
            "    result = []\n"
            "    for i in range(1, n + 1):\n"
            "        for j in range(i + 1, n + 1):\n"
            "            if gcd(i, j) == 1:\n"
            "                result.append((i, j))\n"
            "    return result\n"
        ),
        "coprime_pairs",
        (4,),
        [(1, 2), (1, 3), (1, 4), (2, 3), (3, 4)],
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
        time_sizes=[250, 500, 1000],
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
    ((1,), []),
    ((4,), [(1, 2), (1, 3), (1, 4), (2, 3), (3, 4)]),
    (
        (6,),
        [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5), (5, 6)],
    ),
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [(0,), (1,), (2,), (True,), (30,), (127,), (128,), (129,)]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
DECOYS = [("coprime_self_decoy", (1,)), ("coprime_order_decoy", (4,))]


@pytest.mark.parametrize("name, args", DECOYS)
def test_decoys_fail_on_their_counterexample(name, args):
    assert not same(call(name, args), ORACLE(*copy.deepcopy(args))), name


# -- adversarial: either side of the 128 cutoff, primes, a highly composite n -------------------------------------------------
def adversarial_cases():
    return [(127,), (128,), (131,), (210,)]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the fast path does not take must behave like the scan -------
FALLBACK = [(-2,), (3.0,), ("3",)]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- wiring: --run identifies it, measures it, withholds the rewrite -------------------
@pytest.mark.parametrize("source, fn, args, expected", SOURCES)
def test_identified_but_rewrite_withheld(tmp_path, source, fn, args, expected):
    # the output has ~0.3 n^2 pairs, so both sides are O(n^2): a constant factor, no rewrite
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert "rewrite_skipped" in dyn
    assert not out.exists()


def test_regression_ranking_times_the_sieve_steeper(tmp_path, monkeypatch):
    # coprime_sieve slices in C above n = 128: its line slope (~1.2) is below the
    # gcd loop's (~2), so only its timed slope (~2.3) ranks it. Single-shot timings
    # let it win on 3.11 CI, and its line counts then claimed a speedup.
    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCES[0][0], opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["replacement"]["origin"] == "library coprime_gcd"
    assert "rewrite_skipped" in dyn
    assert not out.exists()


def test_regression_sieve_line_counts_alone_would_rank_it_first():
    # control: without timing the sieve looks linear-ish, so the test above is
    # decided by timing, not by line counts
    slopes = {
        name: acl.measure_growth(lib(name), acl.SPECS[SPEC], analysis.RANK_SIZES).slope
        for name in ("coprime_sieve", "coprime_gcd")
    }
    assert slopes["coprime_sieve"] < slopes["coprime_gcd"] - 0.3


def test_replacement_is_faster_on_a_large_input():
    args = (500,)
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
