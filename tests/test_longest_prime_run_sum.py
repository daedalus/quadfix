"""Tests for longest_prime_run_sum: the sum of the first longest run of consecutive items with a prime total <= L (Euler 50)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "longest_prime_run_sum"
SURFACE = {
    "slice_sums": (
        "def f(a, L):\n"
        "    best = None\n"
        "    best_len = 0\n"
        "    for i in range(len(a)):\n"
        "        for k in range(1, len(a) - i + 1):\n"
        "            total = sum(a[i : i + k])\n"
        "            if total > L:\n"
        "                break\n"
        "            if k > best_len and total >= 2:\n"
        "                d = 2\n"
        "                while d * d <= total:\n"
        "                    if total % d == 0:\n"
        "                        break\n"
        "                    d += 1\n"
        "                if d * d > total:\n"
        "                    best_len = k\n"
        "                    best = total\n"
        "    return best\n"
    ),
    "wide_scan": (
        "def f(a, L):\n"
        "    best = None\n"
        "    best_len = 0\n"
        "    for i in range(len(a)):\n"
        "        total = 0\n"
        "        for j in range(i, len(a)):\n"
        "            total += a[j]\n"
        "            if total > L:\n"
        "                break\n"
        "            if j - i + 1 > best_len:\n"
        "                prime = True\n"
        "                for d in range(2, total):\n"
        "                    if total % d == 0:\n"
        "                        prime = False\n"
        "                if total >= 2 and prime:\n"
        "                    best_len = j - i + 1\n"
        "                    best = total\n"
        "    return best\n"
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


def prime(m):
    # primality by divisor count, independent of the trial-division in the impls
    return m >= 2 and sum(1 for d in range(1, m + 1) if m % d == 0) == 2


def reference(a, L):
    # independent of the oracle and of the library (Rule 27): runs enumerated by
    # their end, primality by divisor count, the first of the longest wins
    runs = []
    for end in range(len(a)):
        total = 0
        for start in range(end, -1, -1):
            total += a[start]
            if total > L:
                break
            if prime(total):
                runs.append((end - start + 1, start, total))
    if not runs:
        return None
    longest = max(r[0] for r in runs)
    return min((r for r in runs if r[0] == longest), key=lambda r: r[1])[2]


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
    "a, L, expected",
    [
        ([], 5, None),
        ([1], 5, None),  # 1 is not prime
        ([2], 5, 2),
        ([4], 5, None),
        ([1, 2], 5, 3),  # [1, 2] is the prime run of length 2
        ([2, 3, 5], 10, 5),  # [2, 3] = 5; [2, 3, 5] = 10 is composite
        ([0, 0, 2, 1], 3, 3),  # the whole run [0, 0, 2, 1] sums to 3
    ],
)
def test_oracle_values_by_hand(a, L, expected):
    assert acl.oracle_longest_prime_run_sum(a, L) == expected


def test_oracle_matches_the_independent_reference():
    for a in ([], [0], [1, 2], [2, 3, 5], [0, 0, 2, 1], [1, 2, 1, 2], [3, 3, 3, 2]):
        for L in range(0, 14):
            assert acl.oracle_longest_prime_run_sum(a, L) == reference(a, L), (a, L)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("a, L", [([], 0), ([0], 0), ([2], 0), ([2], 1), ([0, 0], 0)])
def test_edge_cases_match_the_reference(a, L):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, L)) == ("ok", reference(a, L)), (name, a, L)


@pytest.mark.parametrize("a, L", [([True, 2], 5), ([2, 3], True), ([2, 3], 5.0), (None, 5)])
def test_out_of_domain_keeps_the_reference_form(a, L):
    slow = acl.run_safe(lib("longest_prime_run_sum_scan"), (a, L))
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, L)) == slow, (name, a, L)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the first qualifying run, not the longest: [2, 1] with L = 3 gives
    # [2] = 2, not the whole-run 3
    assert lib("longest_prime_run_sum_first_decoy")([2, 1], 3) == 2
    assert reference([2, 1], 3) == 3
    assert lib("longest_prime_run_sum_first_decoy")([0, 0, 2, 1], 3) == 2
    assert reference([0, 0, 2, 1], 3) == 3
    assert lib("longest_prime_run_sum_first_decoy")([2], 5) == reference([2], 5)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_50():
    fast = lib("longest_prime_run_sum_running")
    # Euler 50: the prime below one million written as the most consecutive
    # primes is 997651, the run of 543 primes from 7
    sieve = bytearray([1]) * 2 + bytearray([1]) * (10**6 - 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, 1000):
        if sieve[p]:
            sieve[p * p :: p] = bytearray(len(sieve[p * p :: p]))
    primes = [p for p in range(10**6 + 1) if sieve[p]]
    assert len(primes) == 78498
    assert fast(primes, 10**6) == 997651
    assert fast([2, 3, 5, 7, 11, 13], 100) == reference([2, 3, 5, 7, 11, 13], 100)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "longest_prime_run_sum_scan")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library longest_prime_run_sum_running"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [([2, 3, 5], 10), ([0, 0, 2, 1], 3), ([2, 3, 5, 7, 11, 13], 100)]:
        assert namespace["longest_prime_run_sum_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("longest_prime_run_sum_scan"), lib("longest_prime_run_sum_running")
    a, L = [1] * 300, 150
    t0 = time.perf_counter()
    expected = slow(a, L)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(a, L)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
