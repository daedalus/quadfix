"""Tests for rotated_search: halving the bracket in a rotated sorted list."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "rotated_search"
SURFACE = (
    "def find_rotated(a, t):\n"
    "    for i, x in enumerate(a):\n"
    "        if x == t:\n"
    "            return i\n"
    "    return -1\n"
)


def reference(a, t):
    """First position by list.index, independent of the oracle (Rule 27)."""
    for i in range(len(a)):
        if a[i] == t:
            return i
    return -1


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
    ([], 1, -1),
    ([1], 1, 0),
    ([1], 2, -1),
    ([4, 5, 6, 7, 0, 1, 2], 0, 4),
    ([4, 5, 6, 7, 0, 1, 2], 3, -1),
    ([2, 1], 1, 1),
    ([3, 1, 1, 1], 1, 1),  # duplicates: the first one
    ([1, 1, 3, 1], 3, 2),
]


@pytest.mark.parametrize("a, t, want", HAND)
def test_values_by_hand(a, t, want):
    assert acl.SPECS[SPEC].oracle(a, t) == want
    assert reference(a, t) == want
    assert lib("rsearch_bisect")(a, t) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # plain binary search over the whole list loses the rotation
    assert lib("rsearch_plain_decoy")([4, 5, 6, 7, 0, 1, 2], 0) == -1
    assert reference([4, 5, 6, 7, 0, 1, 2], 0) == 4
    # comparing only with the middle value takes the wrong half on a rotation
    assert lib("rsearch_nobracket_decoy")([2, 3, 1], 1) == -1
    assert reference([2, 3, 1], 1) == 2


# -- adversarial: every rotation of a sorted list, long input ----------------
@pytest.mark.parametrize(
    "a, t",
    [
        (list(range(100)), 99),
        ([i % 100 for i in range(50, 100)] + list(range(50)), 0),
        ([1] * 50 + [0] + [1] * 50, 0),
        (([3, 1, 1, 1, 1] * 20), 3),
    ],
)
def test_adversarial_inputs(a, t):
    assert lib("rsearch_bisect")(a, t) == reference(a, t)


def test_wiring_prefers_the_bisect():
    # a plain search identifies as binary_search first (a sorted list is a
    # rotation), so the wiring is checked on the registry directly
    _src, origin = acl.replacement_for(SPEC)
    assert origin == "library rsearch_bisect"
