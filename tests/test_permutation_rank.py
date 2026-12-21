"""Tests for permutation_rank: a Fenwick tree instead of rescanning the suffix."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl

SPEC = "permutation_rank"
SURFACE = (
    "def lex_rank(perm):\n"
    "    rank = 0\n"
    "    n = len(perm)\n"
    "    fact = [1] * (n + 1)\n"
    "    for i in range(1, n + 1):\n"
    "        fact[i] = fact[i - 1] * i\n"
    "    for i in range(n):\n"
    "        smaller = 0\n"
    "        for j in range(i + 1, n):\n"
    "            if perm[j] < perm[i]:\n"
    "                smaller += 1\n"
    "        rank += smaller * fact[n - 1 - i]\n"
    "    return rank\n"
)


def reference(perm):
    """Step through the orderings of sorted(perm) with next-permutation until
    perm appears (Rule 27)."""
    cur = sorted(perm)
    rank = 0
    while cur != list(perm):
        i = len(cur) - 2
        while cur[i] >= cur[i + 1]:
            i -= 1
        j = len(cur) - 1
        while cur[j] <= cur[i]:
            j -= 1
        cur[i], cur[j] = cur[j], cur[i]
        cur[i + 1 :] = reversed(cur[i + 1 :])
        rank += 1
    return rank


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
        sizes=[200, 400, 800],
        time_sizes=[2000, 4000, 8000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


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


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    ([], 0),
    ([5], 0),
    ([0, 1], 0),
    ([1, 0], 1),
    ([1, 2, 0], 3),  # 012 021 102 120
    ([2, 1, 0], 5),
    ([30, 10, 20], 4),  # values, not 0..n-1
    ([2, 7, 8, 3, 9, 1, 5, 4, 6, 0], 999999),  # Euler 24 backwards
]


@pytest.mark.parametrize("perm, want", HAND)
def test_values_by_hand(perm, want):
    assert acl.SPECS[SPEC].oracle(perm) == want
    assert reference(perm) == want
    assert lib("prank_fenwick")(perm) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("perm", [[], [0], [-3, -1, -2], [True, 0], ["b", "a", "c"], [0.5, -1, 2]])
def test_edge_cases_match_oracle(perm):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((perm,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (perm,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the item counted among the smaller ones (query after insert)
    assert lib("prank_selfcount_decoy")([0]) == 1
    assert reference([0]) == 0
    # smaller items anywhere, not only later: the value's rank
    assert lib("prank_anywhere_decoy")([0, 1]) == 1
    assert reference([0, 1]) == 0


# -- the oracle's counted branch (LEHMER_FROM items and up) ------------------
def listed_rank(perm):
    """Position among the listed orderings: the definition, written here (Rule 27)."""
    return sorted(itertools.permutations(perm)).index(tuple(perm))


def test_control_listed_rank_against_itself():
    # Rule 19: the definition agrees with itself and with a hand value
    assert listed_rank([1, 2, 0]) == listed_rank([1, 2, 0]) == 3


@pytest.mark.parametrize("items", [[0, 1, 2, 3, 4, 5], [-2, True, 0.5, 7, -9, 3]])
def test_lehmer_rank_counts_the_listed_position(items):
    # every ordering of 6 items, mixed bool/float/negative ones too
    for perm in itertools.permutations(items):
        assert acl.lehmer_rank(list(perm)) == listed_rank(perm)


def test_oracle_switches_branch_at_lehmer_from():
    # falsification: either side of the switch gives the listed position
    rng = random.Random(3)
    for n in (acl.LEHMER_FROM - 1, acl.LEHMER_FROM):
        perm = rng.sample(range(-20, 20), n)
        assert acl.SPECS[SPEC].oracle(perm) == listed_rank(perm)


# -- adversarial: every permutation of 5, a shuffled long one ---------------
def test_adversarial_every_small_perm_round_trips():
    nth = lib("nthperm_factoradic")
    items = [0, 1, 2, 3, 4]
    for r in range(120):
        assert lib("prank_fenwick")(list(nth(items, r))) == r


def test_adversarial_long_perm_matches_the_scan():
    perm = list(range(300))
    random.Random(7).shuffle(perm)
    assert lib("prank_fenwick")(perm) == lib("prank_scan")(perm)


# -- growth: the scan rereads the suffix, the tree answers in log n --------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("prank_scan"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("prank_fenwick"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the tree impl ------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library prank_fenwick"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["lex_rank"]([1, 2, 0]) == 3
