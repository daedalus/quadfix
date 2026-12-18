"""Tests for subarray_xor_k: prefix XORs in a dict instead of every run."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "subarray_xor_k"
SURFACE = (
    "def runs(xs, k):\n"
    "    count = 0\n"
    "    for i in range(len(xs)):\n"
    "        acc = 0\n"
    "        for j in range(i, len(xs)):\n"
    "            acc ^= xs[j]\n"
    "            if acc == k:\n"
    "                count += 1\n"
    "    return count\n"
)


def reference(a, k):
    """Every (i, j) run XORed from scratch (Rule 27)."""
    count = 0
    for i in range(len(a)):
        for j in range(i, len(a)):
            acc = 0
            for x in a[i : j + 1]:
                acc ^= x
            count += acc == k
    return count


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
    ([], 0, 0),
    ([5], 5, 1),
    ([5], 0, 0),
    ([1, 2, 3], 3, 2),  # [1, 2] and [3]
    ([1, 2, 3], 0, 1),  # [1, 2, 3]
    ([0, 0, 0], 0, 6),  # every run
    ([4, -4], -8, 1),  # 4 ^ -4 == -8
    ([True, 1], 0, 1),  # True ^ 1 == 0
]


@pytest.mark.parametrize("a, k, want", HAND)
def test_values_by_hand(a, k, want):
    assert acl.SPECS[SPEC].oracle(a, k) == want
    assert reference(a, k) == want
    assert lib("sxk_prefix")(a, k) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # no {0: 1} seed: a run starting at index 0 is never counted
    assert lib("sxk_noseed_decoy")([2], 2) == 0
    assert reference([2], 2) == 1


# -- adversarial: negatives, huge ints, a long list, a non-int k ------------
@pytest.mark.parametrize(
    "a, k",
    [
        ([-1, -2, 3, -4, 7], -6),
        ([2**70, 1, 2**70, 1], 0),
        ([random.Random(3).randint(0, 15) for _ in range(300)], 6),
        ([1, 2, 3], 3.0),  # 3 == 3.0: the scan path compares by ==
    ],
)
def test_adversarial_inputs(a, k):
    assert lib("sxk_prefix")(a, k) == reference(a, k)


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
    assert dyn["replacement"]["origin"] == "library sxk_prefix"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["runs"]([1, 2, 3], 3) == 2
