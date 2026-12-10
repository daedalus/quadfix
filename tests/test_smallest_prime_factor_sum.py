"""Tests for smallest_prime_factor_sum: the smallest prime factors of 2..n summed (Euler 521)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "smallest_prime_factor_sum"
SURFACE = {
    "smpf_helper_inline": (
        "def S(L):\n"
        "    tmp = 0\n"
        "    for i in range(2, L + 1):\n"
        "        p = 2\n"
        "        while i % p != 0:\n"
        "            p += 1\n"
        "        tmp += p\n"
        "    return tmp\n"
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
    # independent of the oracle and of the library (Rule 27): each prime p adds p for every k
    # in 2..n it divides with no smaller prime dividing k
    primes = [p for p in range(2, n + 1) if all(p % q for q in range(2, p))]
    return sum(
        p
        for k in range(2, n + 1)
        for i, p in enumerate(primes)
        if k % p == 0 and all(k % q for q in primes[:i])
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


@pytest.mark.parametrize("n, expected", [(-1, 0), (0, 0), (1, 0), (2, 2), (6, 14), (10, 28)])
def test_oracle_values_by_hand(n, expected):
    # 7..10: 7 + 2 + 3 + 2
    assert acl.oracle_smallest_prime_factor_sum(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 150):
        assert acl.oracle_smallest_prime_factor_sum(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 49, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("smallest_prime_factor_sum_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 1 has no prime factor
    assert lib("smallest_prime_factor_sum_with_one_decoy")(1) == 1
    assert reference(1) == 0


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_521_and_prime_squares():
    fast = lib("smallest_prime_factor_sum_sieve")
    assert fast(100) == 1257  # Euler 521: S(100) = 1257
    for n in (8, 9, 24, 25, 26, 120, 121, 122):
        assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(
        s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "smallest_prime_factor_sum_trial"
    )
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library smallest_prime_factor_sum_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (100,)]:
        assert namespace["smallest_prime_factor_sum_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("smallest_prime_factor_sum_trial"), lib("smallest_prime_factor_sum_sieve")
    t0 = time.perf_counter()
    expected = slow(*(20000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(20000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
