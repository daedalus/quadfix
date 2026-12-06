"""Tests for the primes_upto problem: every prime p <= n, ascending."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "primes_upto"
SOURCE_TRIAL = (
    "def sieve_naive(n):\n"
    "    primes = []\n"
    "\n"
    "    for x in range(2, n + 1):\n"
    "        is_prime = True\n"
    "\n"
    "        for d in range(2, x):\n"
    "            if x % d == 0:\n"
    "                is_prime = False\n"
    "                break\n"
    "\n"
    "        if is_prime:\n"
    "            primes.append(x)\n"
    "\n"
    "    return primes\n"
)
SOURCE_ROOT = (
    "def primes(n):\n"
    "    out = []\n"
    "\n"
    "    for x in range(2, n + 1):\n"
    "        d = 2\n"
    "\n"
    "        while d * d <= x:\n"
    "            if x % d == 0:\n"
    "                break\n"
    "            d += 1\n"
    "        else:\n"
    "            out.append(x)\n"
    "\n"
    "    return out\n"
)
SOURCE_ALL = (
    "def primes(n):\n    return [x for x in range(2, n + 1) if all(x % d for d in range(2, x))]\n"
)
SURFACE = {"trial": SOURCE_TRIAL, "root": SOURCE_ROOT, "all": SOURCE_ALL}
HAND_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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


# -- oracle by hand: the 22 primes below 80 (Rule 27) ------------------------
@pytest.mark.parametrize("n", [-5, 0, 1])
def test_oracle_has_no_primes_below_two(n):
    assert acl.oracle_primes_upto(n) == []


def test_oracle_values_by_hand():
    assert acl.oracle_primes_upto(2) == [2]
    assert acl.oracle_primes_upto(10) == [2, 3, 5, 7]
    assert acl.oracle_primes_upto(79) == HAND_PRIMES
    assert acl.oracle_primes_upto(80) == HAND_PRIMES


# -- edge cases (Rule 29): bounds that are prime, square, prime square, bools --
@pytest.mark.parametrize(
    "n", [-1, 0, 1, 2, 3, 4, 8, 9, 15, 16, 17, 24, 25, 48, 49, 97, 100, True, False]
)
def test_edge_cases_match_the_oracle(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", acl.oracle_primes_upto(int(n))), (name, n)


def test_pi_of_n_known_counts():
    # pi(100) = 25, pi(1000) = 168, pi(10000) = 1229: known values, not the oracle
    for name in impls(False):
        fn = lib(name)
        assert [len(fn(n)) for n in (100, 1000)] == [25, 168], name
    assert len(lib("primes_eratosthenes")(10000)) == 1229


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # the marking loop stops before sqrt(n) when n is a perfect square: 4 stays "prime"
    assert lib("primes_short_root_decoy")(4) != acl.oracle_primes_upto(4)
    # marking from p itself removes p: 2 vanishes from 4's primes
    assert lib("primes_mark_self_decoy")(4) != acl.oracle_primes_upto(4)


# -- adversarial: out-of-domain args keep the reference form's behaviour -------
@pytest.mark.parametrize("n", [1.5, 2.0, 10.5, 20.0, 30.5, "7", None])
def test_out_of_domain_matches_the_reference_form(n):
    slow = acl.run_safe(lib("primes_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_trial_loop_to_the_sieve(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_TRIAL, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library primes_eratosthenes"
    namespace = namespace_of(out.read_text())
    assert namespace["sieve_naive"](30) == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    assert namespace["sieve_naive"](1) == []


# -- growth and never-slower (Rule 33) ----------------------------------------------
def best_of(fn, arg, repeat):
    best = float("inf")
    for _ in range(repeat):
        t0 = time.perf_counter()
        fn(arg)
        best = min(best, time.perf_counter() - t0)
    return best


def test_sieve_is_faster_than_trial_division_on_a_large_input():
    slow, fast = lib("primes_trial"), lib("primes_eratosthenes")
    assert fast(5000) == slow(5000)
    assert best_of(fast, 5000, 3) < best_of(slow, 5000, 3)


@pytest.mark.parametrize("n", [2, 10, 15, 16, 20, 50, 200])
def test_sieve_is_not_slower_on_small_input(n):
    # interleaved min-of-N over the smallest sizes where the setup cost shows
    slow, fast = lib("primes_trial"), lib("primes_eratosthenes")
    best_slow = best_fast = float("inf")
    for _ in range(300):
        t0 = time.perf_counter()
        slow(n)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        fast(n)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert best_fast < best_slow * 1.25  # a gap inside timer noise
