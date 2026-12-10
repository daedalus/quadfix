"""Tests for smallest_factor_upto: the smallest prime factor of k for k = 0..n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "smallest_factor_upto"
SURFACE = {
    "smpf_primes": (
        "def spfs(n):\n"
        "    out = []\n"
        "    for k in range(n + 1):\n"
        "        if k < 2:\n"
        "            out.append(k)\n"
        "        else:\n"
        "            out.append(min(p for p in range(2, k + 1) if k % p == 0))\n"
        "    return out\n"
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
    # independent of the oracle and of the library (Rule 27): the least prime p (by trial
    # division of p) that divides k
    def is_prime(p):
        return all(p % q for q in range(2, p))

    return [
        k if k < 2 else min(p for p in range(2, k + 1) if k % p == 0 and is_prime(p))
        for k in range(n + 1)
    ]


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


def test_oracle_values_by_hand():
    # 15 = 3 * 5, 49 = 7^2, 97 prime
    assert acl.oracle_smallest_factor_upto(6) == [0, 1, 2, 3, 2, 5, 2]
    table = acl.oracle_smallest_factor_upto(97)
    assert (table[15], table[49], table[97]) == (3, 7, 97)
    assert acl.oracle_smallest_factor_upto(0) == [0]
    assert acl.oracle_smallest_factor_upto(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_smallest_factor_upto(300) == reference(300)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 16, 49, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("smallest_factor_upto_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 6 = 2 * 3: 3 overwrites 2
    assert lib("smallest_factor_upto_largest_decoy")(6)[6] == 3
    assert reference(6)[6] == 2
    assert lib("smallest_factor_upto_largest_decoy")(5) == reference(5)


# -- adversarial -------------------------------------------------------------


def test_adversarial_prime_squares_and_semiprimes():
    spf = lib("smallest_factor_upto_sieve")(10_000)
    for k, p in ((97 * 97, 97), (89 * 101, 89), (2 * 4999, 2), (9973, 9973), (3 * 3 * 1109, 3)):
        assert spf[k] == p, k


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "smallest_factor_upto_trial")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library smallest_factor_upto_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["smallest_factor_upto_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("smallest_factor_upto_trial"), lib("smallest_factor_upto_sieve")
    t0 = time.perf_counter()
    expected = slow(*(5000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(5000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
