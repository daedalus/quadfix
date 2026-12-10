"""Tests for streak_count: how many n with 1 < n < N have streak(n) == s (Euler 601)."""

from __future__ import annotations

import argparse
import math
import time

import pytest

import quadfix.acl as acl

SPEC = "streak_count"
SOURCE = (
    "def P(s, N):\n"
    "    count = 0\n"
    "    for n in range(2, N):\n"
    "        k = 1\n"
    "        while (n + k) % (k + 1) == 0:\n"
    "            k += 1\n"
    "        if k == s:\n"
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


def reference(s, n_max):
    # independent of the oracle and of the library (Rule 27): streak(n) = s iff n - 1 is a
    # multiple of lcm(1..s) and not of lcm(1..s+1), counted by listing
    lcm_s, lcm_next = math.lcm(*range(1, s + 1)), math.lcm(*range(1, s + 2))
    return sum(1 for n in range(2, n_max) if (n - 1) % lcm_s == 0 and (n - 1) % lcm_next)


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
@pytest.mark.parametrize(
    "args, expected",
    [((3, 14), 1), ((6, 10**6), 14286), ((1, 4), 1), ((2, 4), 1), ((1, 0), 0), ((1, 2), 0)],
)
def test_oracle_values_by_hand(args, expected):
    # Euler 601: streak(13) = 4, P(3, 14) = 1 (n = 7), P(6, 10^6) = 14286
    assert acl.oracle_streak_count(*args) == expected


def test_oracle_matches_the_independent_reference():
    for s in range(1, 6):
        for n_max in range(0, 400, 7):
            assert acl.oracle_streak_count(s, n_max) == reference(s, n_max), (s, n_max)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("args", [(1, 0), (1, 1), (1, 2), (1, 3), (2, 3), (9, 100), (1, -5)])
def test_edge_cases_match_the_oracle(args):
    expected = acl.oracle_streak_count(*args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), (name, args)


@pytest.mark.parametrize("args", [(0, 50), (-1, 50), (True, 50), (2.0, 50), (2, 50.0), (None, 5)])
def test_out_of_domain_keeps_the_reference_form(args):
    slow = acl.run_safe(lib("streak_count_walk"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


def test_wide_bound_is_exact():
    # Euler 601's sum over s = 1..31 of P(s, 4^s), checked term by term against the reference
    fast = lib("streak_count_lcm")
    for s in range(1, 9):
        assert fast(s, 4**s) == reference(s, 4**s), s
    assert fast(31, 4**31) == (4**31 - 2) // math.lcm(*range(1, 32)) - (4**31 - 2) // math.lcm(
        *range(1, 33)
    )


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # streak(3) = 2, but 3 - 1 is a multiple of lcm(1) = 1: the first term alone counts it
    assert lib("streak_count_first_term_decoy")(1, 4) == 2
    assert acl.oracle_streak_count(1, 4) == 1


# -- adversarial: bounds right at multiples of the lcm ------------------------
def test_adversarial_bounds_at_lcm_multiples():
    fast = lib("streak_count_lcm")
    for s in range(1, 5):
        step = math.lcm(*range(1, s + 2))
        for n_max in (step, step + 1, step + 2, 2 * step + 1, 2 * step + 2, 2 * step + 3):
            assert fast(s, n_max) == reference(s, n_max), (s, n_max)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library streak_count_lcm"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in ((3, 14), (1, 4), (2, 1000)):
        assert namespace["P"](*args) == acl.oracle_streak_count(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("streak_count_walk"), lib("streak_count_lcm")
    t0 = time.perf_counter()
    expected = slow(2, 100_000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(2, 100_000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
