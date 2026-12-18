"""Tests for max_xor_subset: a linear basis instead of every subset."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "max_xor_subset"
SURFACE = (
    "def best_xor(a):\n"
    "    basis = []\n"
    "    for x in a:\n"
    "        while x:\n"
    "            b = x.bit_length() - 1\n"
    "            match = next((v for v in basis if v.bit_length() - 1 == b), None)\n"
    "            if match is None:\n"
    "                basis.append(x)\n"
    "                break\n"
    "            x ^= match\n"
    "    best = 0\n"
    "    for v in sorted(basis, key=lambda v: -v.bit_length()):\n"
    "        if best ^ v > best:\n"
    "            best ^= v\n"
    "    return best\n"
)


def reference(a):
    """Fold over items, each taken or not (Rule 27)."""
    best = 0
    for x in a:
        best = max(best, best ^ x)
    # one greedy pass is not enough; do the full set of reachable values
    reach = {0}
    for x in a:
        reach |= {v ^ x for v in reach}
    return max(reach)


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
    ([], 0),
    ([0], 0),
    ([5], 5),
    ([1, 2], 3),
    ([3, 5], 6),  # 3 ^ 5 beats the bitwise or (7 is not reachable)
    ([1, 2, 4], 7),
    ([8, 1, 8], 9),
]


@pytest.mark.parametrize("a, want", HAND)
def test_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(a) == want
    assert reference(a) == want
    assert lib("maxxor_basis")(a) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the bitwise or is not a subset xor ([3, 5] gives 7, but 3 ^ 5 = 6)
    assert lib("maxxor_or_decoy")([3, 5]) == 7
    assert reference([3, 5]) == 6
    # a basis that keeps the first vector per top bit loses combinations
    assert lib("maxxor_noreduce_decoy")([2, 3]) == 2
    assert reference([2, 3]) == 3


# -- adversarial: all bits, repeated tops, a long list ------------------------
@pytest.mark.parametrize(
    "a",
    [
        [1 << b for b in range(10)],
        [7] * 50,
        list(range(100)),
        [i ^ (i >> 1) for i in range(64)],
    ],
)
def test_adversarial_inputs(a):
    assert lib("maxxor_basis")(a) == reference(a)


def test_identified_but_rewrite_withheld(tmp_path):
    # the basis holds at most one value per bit (31 on the worst model), so the scan
    # is linear in n too: a constant factor, no rewrite. At 50..200 the timed slopes
    # are too noisy to tell; 1000..8000 keeps the gap well under SLOPE_MARGIN.
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[1000, 2000, 4000, 8000],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library maxxor_basis"
    assert "rewrite_skipped" in dyn
    assert not out.exists()
