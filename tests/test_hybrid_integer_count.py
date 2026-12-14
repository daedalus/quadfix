"""Tests for hybrid_integer_count: the number of p^q * q^p <= n over primes p < q."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "hybrid_integer_count"
SURFACE = {
    # the p800 shape: a double loop with a trial-division is_prime on both
    "scan": (
        "def count_hybrid(n):\n    total = 0\n    q = 2\n"
        "    while (1 << q) * q * q <= n:\n        p = 2\n"
        "        while p < q and p ** q * q ** p <= n:\n"
        "            prime_p = True\n            d = 2\n"
        "            while d * d <= p:\n                if p % d == 0:\n"
        "                    prime_p = False\n                d += 1\n"
        "            prime_q = True\n            d = 2\n"
        "            while d * d <= q:\n                if q % d == 0:\n"
        "                    prime_q = False\n                d += 1\n"
        "            if prime_p and prime_q:\n                total += 1\n"
        "            p += 1\n        q += 1\n    return total\n"
    ),
    # the sieve plus two pointers, its cost in the sieve loop and the pointer
    # sweep: already the fast shape
    "sieve": (
        "def count_hybrid(n):\n    from math import log\n"
        "    top = n.bit_length()\n"
        "    sieve = bytearray([1]) * (top + 1)\n"
        "    sieve[0] = 0\n    sieve[1] = 0\n    d = 2\n"
        "    while d * d <= top:\n        if sieve[d]:\n"
        "            sieve[d * d :: d] = bytearray(len(range(d * d, top + 1, d)))\n"
        "        d += 1\n"
        "    primes = [i for i in range(2, top + 1) if sieve[i]]\n"
        "    bound = log(n)\n    total = 0\n"
        "    j = len(primes) - 1\n"
        "    for idx in range(len(primes)):\n        p = primes[idx]\n"
        "        if j <= idx:\n            break\n"
        "        while j > idx:\n            q = primes[j]\n"
        "            lhs = q * log(p) + p * log(q)\n"
        "            if lhs > bound + 1e-9:\n                j -= 1\n"
        "                continue\n"
        "            if lhs > bound - 1e-9 and q ** p * p ** q > n:\n"
        "                j -= 1\n"
        "                continue\n            break\n"
        "        total += j - idx\n    return total\n"
    ),
}


def reference(n):
    # independent of the oracle and of the library (Rule 27): every prime pair
    # from a hard-coded trial-division list, counted by one exact comparison
    primes = [i for i in range(2, n.bit_length() + 1) if all(i % d for d in range(2, i))]
    return sum(1 for i, p in enumerate(primes) for q in primes[i + 1 :] if p**q * q**p <= n)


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


def test_oracle_matches_the_independent_reference():
    spec = acl.SPECS[SPEC]
    for args in itertools.chain(spec._exhaustive(), spec._random(random.Random(7))):
        assert spec.oracle(*acl.copy_args(args)) == reference(*acl.copy_args(args)), args


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "n, expected",
    [
        (2, 0),  # 2^3 * 3^2 = 72 is the smallest hybrid integer
        (71, 0),  # strictly below the first one
        (72, 1),  # 2^3 * 3^2 counts at the boundary
        (73, 1),
        (799, 1),
        (800, 2),  # Euler 800's given value: 72 and 2^5 * 5^2 = 800
        (801, 2),
        (6272, 3),  # 2^7 * 7^2 joins
        (3502727631, 12),  # 3^13 * 13^3 at the boundary (the float decoy drops it)
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.SPECS[SPEC].oracle(n) == expected


# -- edge cases (Rule 29): tiny bounds, exact boundaries, one past -----------
@pytest.mark.parametrize(
    "n",
    [2, 3, 4, 5, 71, 72, 73, 799, 800, 801, 6271, 6272, 6273, 30374, 30375, 247807, 247808],
)
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_drops_the_boundary_pair():
    # 3^13 * 13^3 = 3502727631: the two float logs round 3.55e-15 above the
    # bound, so the unguarded comparison excludes the pair that is exactly at
    # the boundary - the guarded form re-checks it in 60-digit decimals
    n = 3502727631
    assert lib("hybrid_integer_count_float_decoy")(n) == reference(n) - 1
    assert lib("hybrid_integer_count_sieve")(n) == reference(n)


# -- adversarial: the Euler 800 check value, and long ranges -------------------
def test_fast_form_matches_the_euler_800_check_value():
    # C(800^800) = 10790 is given by the problem statement; the oracle cannot
    # scan a 2328-digit bound, so this cross-checks the fast form alone
    assert lib("hybrid_integer_count_sieve")(800**800) == 10790


@pytest.mark.parametrize("seed", range(5))
def test_random_bounds_match_the_reference(seed):
    rng = random.Random(seed)
    small_primes = [2, 3, 5, 7, 11, 13]
    for _ in range(40):
        if rng.random() < 0.5:
            n = rng.randint(2, 10**7)
        else:
            p, q = sorted(rng.sample(small_primes, 2))
            n = p**q * q**p + rng.randint(-2, 2)
        assert lib("hybrid_integer_count_sieve")(n) == reference(n), n


def test_wide_bounds_match_the_reference():
    rng = random.Random(5)
    for _ in range(10):
        n = rng.randint(2, 1 << 64)
        assert lib("hybrid_integer_count_sieve")(n) == reference(n), n


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_scan_form(tmp_path):
    # the double loop is visible to the line counter, so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["scan"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library hybrid_integer_count_sieve"
    namespace = namespace_of(out.read_text())
    for n in [72, 800, 6272, 3502727631, 2, 71]:
        assert namespace["count_hybrid"](n) == reference(n), n


def test_sieve_form_is_not_rewritten():
    # the sieve form is already the fast shape: its measured line growth stays
    # ~n, so the rewrite gate holds it back
    report = acl.analyze_program("t.py", SURFACE["sieve"], opts())
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["growth"]["label"] == "~n"
    assert dyn.get("rewrite_skipped") == "replacement is not measurably faster"


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("hybrid_integer_count_scan"), lib("hybrid_integer_count_sieve")
    for n in (1 << 3000, 1 << 2200):
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(n)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(n)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(lib("hybrid_integer_count_sieve"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
