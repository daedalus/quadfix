"""Tests for first_n_primes: the first n primes in ascending order."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "first_n_primes"
SURFACE = {
    "all_earlier": (
        "def primes(n):\n"
        "    found = []\n"
        "    p = 2\n"
        "    while len(found) < n:\n"
        "        if all(p % q for q in found):\n"
        "            found.append(p)\n"
        "        p += 1\n"
        "    return found\n"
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
    # independent of the oracle and of the library (Rule 27): primes have exactly two divisors
    out, k = [], 1
    while len(out) < n:
        k += 1
        if sum(1 for d in range(1, k + 1) if k % d == 0) == 2:
            out.append(k)
    return out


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
    # Euler 7: the 6th prime is 13; the 25th is 97
    assert acl.oracle_first_n_primes(6) == [2, 3, 5, 7, 11, 13]
    assert acl.oracle_first_n_primes(25)[-1] == 97
    assert acl.oracle_first_n_primes(0) == []
    assert acl.oracle_first_n_primes(-1) == []


def test_oracle_matches_the_independent_reference():
    assert acl.oracle_first_n_primes(200) == reference(200)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 5, 6, 7, 26, 97])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("first_n_primes_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # Rosser's bound 2 (ln 2 + ln ln 2) = 0.65 leaves nothing to sieve
    assert lib("first_n_primes_small_bound_decoy")(2) == []
    assert reference(2) == [2, 3]
    assert lib("first_n_primes_small_bound_decoy")(1) == reference(1)


# -- adversarial -------------------------------------------------------------


@pytest.mark.parametrize("n", range(6, 400))
def test_adversarial_every_bound_from_six_holds(n):
    # Rosser's bound is tightest just above n = 6: every n here gets exactly n primes
    assert lib("first_n_primes_sieve")(n) == acl.oracle_first_n_primes(n)


def test_adversarial_euler_7():
    assert lib("first_n_primes_sieve")(10_001)[-1] == 104743


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "first_n_primes_trial")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library first_n_primes_sieve"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (30,)]:
        assert namespace["first_n_primes_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("first_n_primes_trial"), lib("first_n_primes_sieve")
    t0 = time.perf_counter()
    expected = slow(*(3000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(3000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
