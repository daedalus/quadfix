"""Tests for totient: Euler's phi, the k in 1..n coprime to n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "totient"
SOURCE = (
    "def calc_phi(n):\n"
    "    count = 0\n"
    "    for k in range(1, n + 1):\n"
    "        if math.gcd(k, n) == 1:\n"
    "            count += 1\n"
    "    return count\n"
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


def reference(n):
    # independent of the oracle and of the library (Rule 27): strike the multiples of every
    # prime factor from 1..n and count what is left
    alive = set(range(1, n + 1))
    for p in range(2, n + 1):
        if n % p == 0 and all(p % q for q in range(2, p)):
            alive -= set(range(p, n + 1, p))
    return len(alive)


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
    "n, expected", [(1, 1), (2, 1), (9, 6), (10, 4), (12, 4), (97, 96), (100, 40), (0, 0)]
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_totient(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 400):
        assert acl.oracle_totient(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 25, 49, 64, 210, 997, 1024, 9409])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [-5, True, 3.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("totient_gcd_count"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


def test_wide_ints_are_exact():
    # past 2^53, where `int(n * (1 - 1 / p))` (calc_phi_2 as written in Euler 69/70) drifts
    n = 2**60 * 3**5 * 1000003
    assert lib("totient_trial")(n) == 2**59 * (2 * 3**4) * 1000002


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # the prime left above sqrt(n) is never applied: 2 has no p * p <= 2, so phi(2) stays 2
    assert lib("totient_no_leftover_decoy")(2) == 2
    assert reference(2) == 1


# -- adversarial: primes, prime squares and one large prime factor ------------
@pytest.mark.parametrize("n", [2, 3, 4, 9, 11, 22, 121, 242, 1009, 2018, 3 * 1009])
def test_adversarial_leftover_primes(n):
    assert lib("totient_trial")(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", PROGRAM, opts(rewrite=str(out)))
    dyn = next(f for f in report["functions"] if f["name"] == "calc_phi")["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library totient_trial"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (1, 2, 12, 97, 1000):
        assert namespace["calc_phi"](n) == reference(n), n


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("totient_gcd_count"), lib("totient_trial")
    t0 = time.perf_counter()
    expected = slow(100_003)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(100_003)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
