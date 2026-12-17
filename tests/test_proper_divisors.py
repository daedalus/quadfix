"""Tests for proper_divisors: one pass to the square root instead of one per candidate."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "proper_divisors"
SURFACE = "def divisors_below(n):\n    return [d for d in range(1, n) if n % d == 0]\n"


def reference(n):
    """Divisors below n built from the prime factorization (Rule 27)."""
    if n <= 1:
        return []
    m = n
    factors = []
    p = 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            factors.append((p, e))
        p += 1
    if m > 1:
        factors.append((m, 1))
    out = [1]
    for p, e in factors:
        out = [d * p**k for d in out for k in range(e + 1)]
    return sorted(d for d in out if d < n)


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    (-6, []),
    (0, []),
    (1, []),
    (2, [1]),  # prime
    (4, [1, 2]),  # the square root pairs with itself
    (12, [1, 2, 3, 4, 6]),
    (49, [1, 7]),
    (97, [1]),
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    assert acl.SPECS[SPEC].oracle(n) == want
    assert reference(n) == want
    assert lib("divisors_pairs")(n) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the square root never paired (strict loop bound)
    assert lib("divisors_strict_decoy")(4) == [1]
    assert reference(4) == [1, 2]
    # n counted among its own proper divisors
    assert lib("divisors_include_n_decoy")(2) == [1, 2]
    assert reference(2) == [1]


# -- adversarial: primes, squares, highly composite, long input -------------
@pytest.mark.parametrize("n", [999983, 10**6, 720720, 2**20, 999999, 123456])
def test_adversarial_inputs(n):
    assert lib("divisors_pairs")(n) == reference(n)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[100, 200, 400],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library divisors_pairs"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["divisors_below"](36) == [1, 2, 3, 4, 6, 9, 12, 18]
