"""Tests for stock_k_transactions: at most k buy-sell rounds, one rolling minimum."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "stock_k_transactions"
SURFACE = (
    "def best_trades(prices, k):\n"
    "    n = len(prices)\n"
    "    table = [[0] * (k + 1) for _ in range(n + 1)]\n"
    "    for i in range(1, n + 1):\n"
    "        for j in range(1, k + 1):\n"
    "            table[i][j] = table[i - 1][j]\n"
    "            for m in range(i):\n"
    "                table[i][j] = max(\n"
    "                    table[i][j], table[m][j - 1] + prices[i - 1] - prices[m]\n"
    "                )\n"
    "    return table[n][k] if n else 0\n"
)


def reference(prices, k):
    """Recursive choice of buy/sell pairs, independent of the oracle (Rule 27)."""
    n = len(prices)

    def go(day, left):
        if day >= n or left == 0:
            return 0
        option = go(day + 1, left)  # skip this day
        for sell in range(day + 1, n):
            option = max(option, prices[sell] - prices[day] + go(sell + 1, left - 1))
        return option

    return go(0, k)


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
    ([1, 2, 3], 1, 2),
    ([3, 2, 1], 1, 0),  # no rising pair
    ([1, 2, 3, 4, 5], 2, 4),  # one trade already takes it all
    ([1, 4, 2, 5], 1, 4),  # 1 -> 5
    ([1, 4, 2, 5], 2, 6),  # 1 -> 4 and 2 -> 5
    ([], 3, 0),
    ([5], 2, 0),
    ([1, 2], 0, 0),
    ([2, 4, 1], 1, 2),
]


@pytest.mark.parametrize("prices, k, want", HAND)
def test_values_by_hand(prices, k, want):
    assert acl.SPECS[SPEC].oracle(prices, k) == want
    assert reference(prices, k) == want
    assert lib("stock_rolling")(prices, k) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # k ignored: every rising segment summed ([1, 4, 2, 5], k = 1 gives 6, not 4)
    assert lib("stock_greedy_decoy")([1, 4, 2, 5], 1) == 6
    assert reference([1, 4, 2, 5], 1) == 4
    # the same rise counted twice: best[i][j - 1] is read at day i, not i - 1
    assert lib("stock_reuse_decoy")([1, 2, 3], 2) == 4
    assert reference([1, 2, 3], 2) == 2


# -- adversarial: k = 0, k beyond n, zig-zag, long input -----------------------
@pytest.mark.parametrize(
    "prices, k",
    [
        ([1, 2, 3, 4], 0),
        ([1, 2, 3, 4], 10),
        ([5, 1, 5, 1, 5, 1, 5], 2),
        ([i % 7 for i in range(100)], 3),
        (list(range(100)), 50),
    ],
)
def test_adversarial_inputs(prices, k):
    # the memoised definition handles the long inputs; reference() does not
    assert lib("stock_rolling")(prices, k) == acl.SPECS[SPEC].oracle(prices, k)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[50, 100, 200],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library stock_rolling"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["best_trades"]([1, 4, 2, 5], 2) == 6
