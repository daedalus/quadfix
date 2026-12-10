"""Tests for gcd_pair_sum: gcd(i, j) summed over 1 <= i <= j <= N (Euler 625)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "gcd_pair_sum"
SURFACE = {
    "generator": (
        "from math import gcd\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    return sum(gcd(i, j) for i in range(1, n + 1) for j in range(i, n + 1))\n"
    ),
    "all_pairs_halved": (
        "import math\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    s = 0\n"
        "    for j in range(1, n + 1):\n"
        "        for i in range(1, j + 1):\n"
        "            s += math.gcd(j, i)\n"
        "    return s\n"
    ),
}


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
    # independent of the oracle and of the library (Rule 27): Euclid's algorithm on every pair
    total = 0
    for i in range(1, n + 1):
        for j in range(i, n + 1):
            a, b = j, i
            while b:
                a, b = b, a % b
            total += a
    return total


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


@pytest.mark.parametrize("n, expected", [(-1, 0), (0, 0), (1, 1), (2, 4), (3, 9), (10, 122)])
def test_oracle_values_by_hand(n, expected):
    # 3: gcd(1,1..3) = 3, gcd(2,2) + gcd(2,3) = 3, gcd(3,3) = 3; Euler 625: G(10) = 122
    assert acl.oracle_gcd_pair_sum(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 60, 3):
        assert acl.oracle_gcd_pair_sum(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 12, 13])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("gcd_pair_sum_pairs"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the one pair for N = 1 is (1, 1) on the diagonal
    assert lib("gcd_pair_sum_off_diagonal_decoy")(1) == 0
    assert reference(1) == 1
    assert lib("gcd_pair_sum_off_diagonal_decoy")(0) == reference(0)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_625_and_prime_boundaries():
    fast = lib("gcd_pair_sum_totient")
    # 2 + ... values against the pair scan around primes and prime squares
    for n in (24, 25, 48, 49, 97, 120, 121, 500):
        assert fast(n) == reference(n), n
    # Pillai: the column sums sum_{i <= n} gcd(i, n) for n = 1..N add up to G(N)
    pillai = sum(
        sum(d * acl.oracle_totient(n // d) for d in range(1, n + 1) if n % d == 0)
        for n in range(1, 301)
    )
    assert fast(300) == pillai


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "gcd_pair_sum_pairs")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library gcd_pair_sum_totient"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (10,), (200,)]:
        assert namespace["gcd_pair_sum_pairs"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("gcd_pair_sum_pairs"), lib("gcd_pair_sum_totient")
    t0 = time.perf_counter()
    expected = slow(*(1500,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(1500,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
