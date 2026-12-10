"""Tests for reciprocal_pair_count: solutions of 1/x + 1/y = 1/n with 1 <= x <= y (Euler 108)."""

from __future__ import annotations

import argparse
import time
from fractions import Fraction

import pytest

import quadfix.acl as acl

SPEC = "reciprocal_pair_count"
SOURCE = (
    "def nsols(n):\n"
    "    count = 0\n"
    "    for x in range(n + 1, 2 * n + 1):\n"
    "        if (n * x) % (x - n) == 0:\n"
    "            count += 1\n"
    "    return count\n"
)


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
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def reference(n):
    # independent of the oracle and of the library (Rule 27): exact fractions over every x <= y,
    # with y <= n * (n + 1) (x = n + 1 gives the largest y)
    target = Fraction(1, n)
    return sum(
        1
        for x in range(n + 1, 2 * n + 1)
        if (target - Fraction(1, x)).numerator == 1 and (target - Fraction(1, x)).denominator >= x
    )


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize("n, expected", [(1, 1), (2, 2), (4, 3), (6, 5), (12, 8), (1260, 113)])
def test_oracle_values_by_hand(n, expected):
    # Euler 108: n = 4 has 1/5 + 1/20, 1/6 + 1/12, 1/8 + 1/8; 1260 is the first n above 100
    assert acl.oracle_reciprocal_pair_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(1, 300):
        assert acl.oracle_reciprocal_pair_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [1, 2, 3, 4, 9, 30, 64, 97, 210, 961])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [0, -4, True, 4.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("reciprocal_pair_count_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


def test_wide_value_is_exact():
    # 2^30 * 3^10: tau(n^2) = 61 * 21, so (1281 + 1) // 2 solutions
    assert lib("reciprocal_pair_count_divisors")(2**30 * 3**10) == 641


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # tau(1) // 2 = 0 drops x = y = 2: 1/2 + 1/2 = 1
    assert lib("reciprocal_pair_count_half_decoy")(1) == 0
    assert reference(1) == 1


# -- adversarial: primes, prime powers and highly composite n -----------------
@pytest.mark.parametrize("n", [2, 7, 49, 343, 360, 720, 1009, 2520])
def test_adversarial_factorisations(n):
    assert lib("reciprocal_pair_count_divisors")(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library reciprocal_pair_count_divisors"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (1, 4, 1260):
        assert namespace["nsols"](n) == reference(n), n


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("reciprocal_pair_count_scan"), lib("reciprocal_pair_count_divisors")
    t0 = time.perf_counter()
    expected = slow(100_000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(100_000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
