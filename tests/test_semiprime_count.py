"""Tests for semiprime_count: how many k <= n are a product of exactly two primes (Euler 187)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "semiprime_count"
SURFACE = {
    "factor_list": (
        "def semiprimes(n):\n"
        "    count = 0\n"
        "    for k in range(2, n + 1):\n"
        "        fs = []\n"
        "        m = k\n"
        "        d = 2\n"
        "        while m > 1:\n"
        "            while m % d == 0:\n"
        "                fs.append(d)\n"
        "                m //= d\n"
        "            d += 1\n"
        "        if len(fs) == 2:\n"
        "            count += 1\n"
        "    return count\n"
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
    # independent of the oracle and of the library (Rule 27): k with exactly 3 or 4 divisors that
    # are p^2 or p * q (tau(p^2) = 3, tau(pq) = 4, and tau = 4 also for p^3, excluded)
    def tau(k):
        return sum(1 for d in range(1, k + 1) if k % d == 0)

    count = 0
    for k in range(4, n + 1):
        t = tau(k)
        root = round(k ** (1 / 3))
        if t == 3 or (t == 4 and root**3 != k):
            count += 1
    return count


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


@pytest.mark.parametrize("n, expected", [(-1, 0), (3, 0), (4, 1), (6, 2), (10, 4), (30, 10)])
def test_oracle_values_by_hand(n, expected):
    # 4, 6, 9, 10, 14, 15, 21, 22, 25, 26
    assert acl.oracle_semiprime_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 300):
        assert acl.oracle_semiprime_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 3, 4, 8, 9, 49, 99])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("semiprime_count_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 4 = 2 * 2
    assert lib("semiprime_count_no_square_decoy")(4) == 0
    assert reference(4) == 1


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_187_and_prime_squares():
    fast = lib("semiprime_count_lucy")
    assert fast(29) == 10  # Euler 187: ten below thirty
    assert fast(10**6) == 210035  # A066265(6): semiprimes <= 10^6
    for p in (5, 7, 11, 13):
        for n in (p * p - 1, p * p, p * p + 1):
            assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "semiprime_count_trial")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library semiprime_count_lucy"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (4,), (100,)]:
        assert namespace["semiprime_count_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("semiprime_count_trial"), lib("semiprime_count_lucy")
    t0 = time.perf_counter()
    expected = slow(*(3000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(3000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
