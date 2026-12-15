"""Tests for branch-and-bound knapsack search under the knapsack spec."""

from __future__ import annotations

import pytest

import quadfix.acl as acl


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


SPEC = acl.SPECS["knapsack"]


def test_regression_branch_bound_control_against_itself():
    # Rule 19: the oracle must pass its own spec before any impl is judged
    cex, checked = SPEC.verify(SPEC.oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize(
    "args, expected",
    [
        (([1, 2], [1, 3], 1), 1),  # item 0 alone; item 1 is too heavy
        (([], [], 5), 0),
        (([0, 1], [5, 1], 1), 6),  # zero-weight positive is always taken
        (([1, 1], [-3, 2], 2), 2),  # a negative value is never taken
        (([3], [4], 2), 0),  # too heavy for the capacity
        (([2, 2], [3, 3], 3), 3),  # one item, capacity left over
        (([1, 2], [-1, -2], 5), 0),  # all values negative: take nothing
        (([0], [7], 0), 7),  # zero weight fits a zero capacity
    ],
)
def test_branch_bound_hand_values(args, expected):
    assert SPEC.oracle(*args) == expected
    assert lib("knap_branch_bound")(*args) == expected


def test_branch_bound_passes_the_whole_spec():
    cex, checked = SPEC.verify(lib("knap_branch_bound"))
    assert cex is None and checked >= 1


def test_branch_bound_agrees_with_the_table_on_large_inputs():
    table = lib("knap_table")
    fast = lib("knap_branch_bound")
    import random

    # control: the table reference agrees with the oracle, at the small size the
    # exponential oracle can take (it enumerates every subset)
    small = next(SPEC.worst(8, random.Random(8)))
    assert table(*small) == SPEC.oracle(*small)
    for n in (32, 64, 128):
        for args in SPEC.worst(n, random.Random(n)):
            assert fast(*args) == table(*args)


def test_regression_branch_bound_decoy_bound_is_not_an_upper_bound():
    decoy = lib("knap_branch_bound_decoy")
    # bound stops at the first item that does not fit: returns 0, not 1
    assert decoy([1, 2], [1, 3], 1) == 0
    assert SPEC.oracle([1, 2], [1, 3], 1) == 1
    cex, _checked = SPEC.verify(decoy)
    assert cex is not None
