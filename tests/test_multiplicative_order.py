"""Tests for multiplicative_order: phi(n) and its factors instead of a full scan."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl

SPEC = "multiplicative_order"
SURFACE = (
    "def order(a, n):\n"
    "    from math import gcd\n"
    "    if n < 1 or gcd(a, n) != 1:\n"
    "        return None\n"
    "    if n == 1:\n"
    "        return 1\n"
    "    k = 1\n"
    "    while pow(a, k, n) != 1:\n"
    "        k += 1\n"
    "    return k\n"
)


def reference(a, n):
    """Direct pow scan over every exponent (Rule 27)."""
    if n < 1 or math.gcd(a, n) != 1:
        return None
    if n == 1:
        return 1
    for k in range(1, n + 1):
        if pow(a, k, n) == 1:
            return k
    return None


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
    (0, 1, 1),  # the trivial group
    (1, 1, 1),
    (3, 2, 1),  # 3 == 1 (mod 2)
    (1, 5, 1),
    (2, 3, 2),  # 2, 1
    (2, 7, 3),  # 2, 4, 1
    (5, 8, 2),  # 5, 1
    (10, 21, 6),
    (2, 6, None),  # gcd 2: not a unit
    (3, 9, None),  # gcd 3
    (0, 0, None),
]


@pytest.mark.parametrize("a, n, want", HAND)
def test_values_by_hand(a, n, want):
    assert acl.SPECS[SPEC].oracle(a, n) == want
    assert reference(a, n) == want
    assert lib("order_reduce")(a, n) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # phi(n) unreduced: the order of 2 mod 7 is 3, phi(7) = 6
    assert lib("order_phi_decoy")(2, 7) == 6
    assert reference(2, 7) == 3
    # no unit check: the scan falls out at n instead of saying None
    assert lib("order_no_gcd_decoy")(2, 6) == 6
    assert reference(2, 6) is None


# -- adversarial: primes, prime powers, even moduli, long input --------------
@pytest.mark.parametrize("a, n", [(2, 97), (3, 81), (2, 128), (7, 200), (2, 999), (5, 1024)])
def test_adversarial_inputs(a, n):
    assert lib("order_reduce")(a, n) == reference(a, n)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library order_reduce"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["order"](2, 7) == 3
