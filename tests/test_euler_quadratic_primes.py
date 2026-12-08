"""Tests for euler_quadratic_primes: (k, a, b) maximising the run of primes n^2 + a*n + b."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "euler_quadratic_primes"
# the double loop as a user writes it: is_prime is a module-level helper
SOURCE_WALK = (
    "def is_prime(x):\n"
    "    if x < 2:\n"
    "        return False\n"
    "    d = 2\n"
    "    while d * d <= x:\n"
    "        if x % d == 0:\n"
    "            return False\n"
    "        d += 1\n"
    "    return True\n"
    "\n"
    "\n"
    "def find_coeffs_for_euler_quadratic(l):\n"
    "    max_n = 0\n"
    "    max_a = 0\n"
    "    max_b = 0\n"
    "    for a in range(-l, l):\n"
    "        for b in range(-l, l):\n"
    "            c = True\n"
    "            n = -1\n"
    "            while c:\n"
    "                n += 1\n"
    "                fx = n**2 + a * n + b\n"
    "                c = is_prime(fx)\n"
    "                if n > max_n:\n"
    "                    max_n = n\n"
    "                    max_a = a\n"
    "                    max_b = b\n"
    "    return max_n, max_a, max_b\n"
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
    assert len(impls(False)) >= 3 and len(impls(True)) >= 3
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) ---------------------------
def test_oracle_values_by_hand():
    oracle = acl.oracle_euler_quadratic_primes
    assert oracle(0) == (0, 0, 0)  # empty ranges
    assert oracle(-5) == (0, 0, 0)
    assert oracle(2) == (0, 0, 0)  # b in {-2..1}: no prime b, so no run starts
    assert oracle(3) == (2, -1, 2)  # b = 2, a = -1: 2, 2, then 4
    assert oracle(4) == (3, -2, 3)  # b = 3, a = -2: 3, 2, 3, then 6


def test_oracle_first_pair_wins_a_tie():
    # l = 5 has the same run length as l = 4 (3 primes) and keeps the pair found first
    assert acl.oracle_euler_quadratic_primes(5) == (3, -2, 3)


def test_oracle_range_is_half_open():
    # Project Euler 27 (a = -61, b = 971, 71 primes) needs b = 971 in range
    assert acl.oracle_euler_quadratic_primes(971)[0] == 70
    assert acl.oracle_euler_quadratic_primes(972) == (71, -61, 971)


@pytest.mark.parametrize("m", [972, 1000])
def test_guarded_finds_euler_27(m):
    assert lib("euler_quadratic_primes_guarded")(m) == (71, -61, 971)
    assert lib("euler_quadratic_primes_guarded")(971) == acl.oracle_euler_quadratic_primes(971)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("m", [-3, 0, 1, 2, 3, 4, 5, 7, 11, 20, 41])
def test_edge_cases_match_oracle(m):
    expected = acl.oracle_euler_quadratic_primes(m)
    for name in impls(False):
        assert acl.run_safe(lib(name), (m,)) == ("ok", expected), name


def test_guarded_non_int_falls_back_like_the_loops():
    guarded = lib("euler_quadratic_primes_guarded")
    trial = lib("euler_quadratic_primes_trial")
    assert acl.run_safe(guarded, (2.5,)) == acl.run_safe(trial, (2.5,))  # range() rejects floats
    assert guarded(True) == trial(True) == (0, 0, 0)  # bool is not exact int: plain loops


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    oracle = acl.oracle_euler_quadratic_primes
    # upper bound one too high: l = 2 reaches b = 2
    assert lib("euler_quadratic_primes_inclusive_decoy")(2) != oracle(2)
    # last pair of a tie instead of the first
    assert lib("euler_quadratic_primes_last_tie_decoy")(3) != oracle(3)
    # 1 counted as prime: b = 1 starts a run
    assert lib("euler_quadratic_primes_one_decoy")(2) != oracle(2)


# -- wiring: --run identifies it, times it, rewrites it -------------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_WALK, opts(rewrite=str(out)))
    fn = next(f for f in report["functions"] if f["name"] == "find_coeffs_for_euler_quadratic")
    dyn = fn["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library euler_quadratic_primes_guarded"
    assert "sieve" in out.read_text()
