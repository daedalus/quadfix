"""Tests for coin_change_ways: combinations, not permutations, in one DP pass."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "coin_change_ways"
SURFACE = (
    "def ways_to_make(coins, amount):\n"
    "    cs = []\n"
    "    for c in coins:\n"
    "        if c not in cs:\n"
    "            cs.append(c)\n"
    "    coins = cs\n"
    "    if amount < 0:\n"
    "        return 0\n"
    "    if not coins:\n"
    "        return 1 if amount == 0 else 0\n"
    "    total = 0\n"
    "    for count in range(amount // coins[0] + 1):\n"
    "        total += ways_to_make(coins[1:], amount - count * coins[0])\n"
    "    return total\n"
)


def reference(coins, amount):
    """Enumerate multisets as sorted tuples of coins (Rule 27)."""
    seen = set()

    def walk(rest, picked):
        if rest == 0:
            seen.add(tuple(sorted(picked)))
        for c in coins:
            if c <= rest:
                walk(rest - c, picked + [c])

    walk(amount, [])
    return len(seen)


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
    ([1, 2], 3, 2),  # 1+1+1, 1+2 (not 2+1)
    ([2], 3, 0),
    ([1, 2, 5], 5, 4),  # 5, 2+2+1, 2+1+1+1, 1*5
    ([], 0, 1),  # the empty combination
    ([], 5, 0),
    ([1], 0, 1),
    ([3], 9, 1),
]


@pytest.mark.parametrize("coins, amount, want", HAND)
def test_values_by_hand(coins, amount, want):
    assert acl.SPECS[SPEC].oracle(coins, amount) == want
    assert reference(coins, amount) == want
    assert lib("coinways_dp")(coins, amount) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # amount outer, coins inner: counts permutations ([1, 2], 3 gives 3, not 2)
    assert lib("coinways_perm_decoy")([1, 2], 3) == 3
    assert reference([1, 2], 3) == 2
    # the empty combination is never seeded: every amount gives 0
    assert lib("coinways_noseed_decoy")([1], 1) == 0
    assert reference([1], 1) == 1


# -- adversarial: duplicate coins, a coin equal to the amount, a large amount --
@pytest.mark.parametrize(
    "coins, amount",
    [
        ([2, 2, 2], 4),
        ([5, 1], 5),
        ([1, 2, 3, 4], 10),
        ([1], 500),
    ],
)
def test_adversarial_inputs(coins, amount):
    assert lib("coinways_dp")(coins, amount) == reference(coins, amount)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[25, 50, 100],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library coinways_dp"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["ways_to_make"]([1, 2, 5], 5) == 4
