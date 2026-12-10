"""Tests for binom_prime_factor_sum: sum of the prime factors of C(n, r), with multiplicity."""

from __future__ import annotations

import argparse
import math
import time

import pytest

import quadfix.acl as acl

SPEC = "binom_prime_factor_sum"
SOURCE = (
    "def sopfr_binom(n, r):\n"
    "    c = math.comb(n, r)\n"
    "    total = 0\n"
    "    d = 2\n"
    "    while c > 1:\n"
    "        while c % d == 0:\n"
    "            total += d\n"
    "            c //= d\n"
    "        d += 1\n"
    "    return total\n"
)
PROGRAM = "import math\n\n\n" + SOURCE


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


def sopfr(m):
    # sum of prime factors with multiplicity, by repeated smallest-factor division
    total = 0
    while m > 1:
        p = next(d for d in range(2, m + 1) if m % d == 0)
        total += p
        m //= p
    return total


def reference(n, r):
    # independent of the oracle and of the library (Rule 27): C(n, r) = n! / (r! (n-r)!),
    # so the sum over the factors n - r + 1..n minus the sum over 1..r
    return sum(sopfr(k) for k in range(n - r + 1, n + 1)) - sum(sopfr(k) for k in range(1, r + 1))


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
    [((10, 3), 14), ((4, 1), 4), ((4, 2), 5), ((0, 0), 0), ((5, 5), 0), ((7, 1), 7)],
)
def test_oracle_values_by_hand(args, expected):
    # Euler 231: C(10, 3) = 120 = 2^3 * 3 * 5, 2 + 2 + 2 + 3 + 5 = 14
    assert acl.oracle_binom_prime_factor_sum(*args) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 60):
        for r in range(0, n + 1):
            assert acl.oracle_binom_prime_factor_sum(n, r) == reference(n, r), (n, r)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("args", [(0, 0), (1, 0), (1, 1), (2, 1), (64, 32), (97, 1), (100, 99)])
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


@pytest.mark.parametrize("args", [(3, 5), (3, -1), (-3, 1), (True, 1), (4.0, 2), (4, 2.0)])
def test_out_of_domain_keeps_the_reference_form(args):
    slow = acl.run_safe(lib("binom_prime_factor_sum_factor"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


def test_wide_binomial_matches_the_reference():
    # C(1000, 400) has 290 digits; the Legendre count never builds it
    assert lib("binom_prime_factor_sum_legendre")(1000, 400) == reference(1000, 400)


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # C(4, 1) = 4 = 2 * 2: each prime counted once gives 2, not 4
    assert lib("binom_prime_factor_sum_distinct_decoy")(4, 1) == 2
    assert reference(4, 1) == 4
    assert math.comb(4, 1) == 4


# -- adversarial: carries in base p (Kummer) and prime powers ------------------
@pytest.mark.parametrize("args", [(8, 4), (16, 8), (27, 9), (81, 40), (125, 62), (128, 1)])
def test_adversarial_prime_power_carries(args):
    assert lib("binom_prime_factor_sum_legendre")(*args) == reference(*args), args


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", PROGRAM, opts(rewrite=str(out)))
    dyn = next(f for f in report["functions"] if f["name"] == "sopfr_binom")["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library binom_prime_factor_sum_legendre"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in ((10, 3), (4, 1), (50, 25)):
        assert namespace["sopfr_binom"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("binom_prime_factor_sum_factor"), lib("binom_prime_factor_sum_legendre")
    args = (3000, 1500)
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
