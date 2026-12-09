"""Tests for min_coins: fewest coins (unlimited supply) summing to amount, -1 if impossible."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "min_coins"
SOURCE_RECURSIVE = (
    "def change(coins, amount):\n"
    "    if amount == 0:\n"
    "        return 0\n"
    "    best = -1\n"
    "    for c in coins:\n"
    "        if 0 < c <= amount:\n"
    "            sub = change(coins, amount - c)\n"
    "            if sub != -1 and (best == -1 or sub + 1 < best):\n"
    "                best = sub + 1\n"
    "    return best\n"
)
SOURCE_DP_AMOUNTS = (
    "def change(coins, amount):\n"
    "    dp = [0] + [amount + 1] * amount\n"
    "    for a in range(1, amount + 1):\n"
    "        for c in coins:\n"
    "            if c <= a and dp[a - c] + 1 < dp[a]:\n"
    "                dp[a] = dp[a - c] + 1\n"
    "    return dp[amount] if dp[amount] <= amount else -1\n"
)
SOURCE_DP_COINS = (
    "def change(coins, amount):\n"
    "    dp = [0] + [amount + 1] * amount\n"
    "    for c in coins:\n"
    "        for a in range(c, amount + 1):\n"
    "            if dp[a - c] + 1 < dp[a]:\n"
    "                dp[a] = dp[a - c] + 1\n"
    "    return dp[amount] if dp[amount] <= amount else -1\n"
)
SURFACE = {
    "recursive": SOURCE_RECURSIVE,
    "dp_amounts": SOURCE_DP_AMOUNTS,
    "dp_coins": SOURCE_DP_COINS,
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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "coins, amount, expected",
    [
        ([1, 3, 4], 6, 2),  # 3 + 3 beats greedy 4 + 1 + 1
        ([1, 2, 5], 11, 3),  # 5 + 5 + 1
        ([2], 3, -1),  # impossible
        ([], 0, 0),  # no coins needed for amount 0
        ([], 5, -1),  # impossible without coins
        ([1], 0, 0),
        ([1], 7, 7),
        ([5], 10, 2),
        ([3, 4], 6, 2),  # 3 + 3
        ([2, 3], 7, 3),  # 2 + 2 + 3
        ([7], 7, 1),
        ([10, 1], 10, 1),
    ],
)
def test_oracle_values_by_hand(coins, amount, expected):
    assert acl.oracle_min_coins(coins, amount) == expected


# -- edge cases (Rule 29): amount 0, bool amount ------------------------------
@pytest.mark.parametrize("amount", [0, True, False])
def test_edge_cases(amount):
    for name in impls(False):
        assert acl.run_safe(lib(name), ([1, 2], amount)) == (
            "ok",
            acl.oracle_min_coins([1, 2], int(amount)),
        ), (name, amount)


# -- falsification: the greedy decoy is kept for a minimal counterexample -----
def test_decoy_fails_on_its_counterexample():
    # largest-first greedy: 4 + 1 + 1 = 3 coins, optimum is 3 + 3 = 2
    assert lib("min_coins_greedy_decoy")([1, 3, 4], 6) == 3
    assert acl.oracle_min_coins([1, 3, 4], 6) == 2


# -- adversarial: non-positive denominations never help, on every form --------
@pytest.mark.parametrize(
    "coins, amount",
    [
        ([0, 2], 4),  # a 0 coin is useless, not an infinite loop
        ([-1, 2], 4),  # a negative coin is useless
        ([2, 2], 6),  # duplicate denominations
        ([10, 1], 10),  # coin larger than some sub-amounts
        ([4, 6], 7),  # impossible parity
    ],
)
def test_out_of_domain_agrees_between_impls(coins, amount):
    slow = acl.run_safe(lib("min_coins_rec"), (coins, amount))
    for name in impls(False):
        assert acl.run_safe(lib(name), (coins, amount)) == slow, (name, coins, amount)


def test_spec_cases_stay_in_domain():
    # amounts >= 0, denominations >= 1: the oracle and the surface forms live there
    ex, rd = acl.SPECS[SPEC].cases()
    assert all(args[1] >= 0 for args, _expected in ex)
    assert all(args[1] >= 0 for args, _expected in rd)
    assert all(c >= 1 for args, _expected in ex for c in args[0])
    assert all(c >= 1 for args, _expected in rd for c in args[0])


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_dp(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library min_coins_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["change"]([1, 3, 4], 6) == 2
    assert namespace["change"]([2], 3) == -1
    assert namespace["change"]([], 0) == 0
    assert namespace["change"]([1, 2, 5], 11) == 3


# -- growth: try-all recursion is quadratic on the worst shape, DP is linear ----
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("min_coins_rec"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("min_coins_dp"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
