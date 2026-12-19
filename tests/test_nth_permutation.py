"""Tests for nth_permutation: the factorial number system instead of walking n permutations."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "nth_permutation"
SURFACE = (
    "def nth_perm(items, n):\n"
    "    count = 0\n"
    "    for p in itertools.permutations(items):\n"
    "        if count == n:\n"
    "            return p\n"
    "        count += 1\n"
    "    return None\n"
)


def reference(items, n):
    """Build every index order by insertion, sort, pick (Rule 27)."""
    orders = [[]]
    for i in range(len(items)):
        orders = [o[:j] + [i] + o[j:] for o in orders for j in range(len(o) + 1)]
    orders.sort()
    if not 0 <= n < len(orders):
        return None
    return tuple(items[i] for i in orders[n])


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
    ([], 0, ()),
    ([], 1, None),
    ([7], 0, (7,)),
    ([0, 1, 2], 0, (0, 1, 2)),
    ([0, 1, 2], 3, (1, 2, 0)),  # 012 021 102 120
    ([0, 1, 2], 5, (2, 1, 0)),
    ([0, 1, 2], 6, None),  # past 3!
    ([0, 1, 2], -1, None),  # no wraparound
    ([2, 1, 0], 0, (2, 1, 0)),  # by position, not by value
    ([1, 1], 1, (1, 1)),  # duplicates are distinct positions
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 999999, (2, 7, 8, 3, 9, 1, 5, 4, 6, 0)),  # Euler 24
]


@pytest.mark.parametrize("items, n, want", HAND)
def test_values_by_hand(items, n, want):
    assert acl.SPECS[SPEC].oracle(items, n) == want
    assert reference(items, n) == want
    assert lib("nthperm_factoradic")(items, n) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "items, n",
    [
        ([0, 1], True),  # 1 == True
        ([0, 1], False),
        ([[1], [0]], 1),  # unhashable items
        ("abc", 4),  # a string is a sequence of items
        ([float("nan"), 0], 1),
        ([-3, -1, -2], 2),
    ],
)
def test_edge_cases_match_oracle(items, n):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((items, n)))
    for name in impls(False):
        assert acl.same_behaviour(acl.run_safe(lib(name), (items, n)), ("ok", expected)), name


def test_float_index_takes_the_scan():
    # outside the spec (n is an int), but the guard keeps the scan's answer
    assert lib("nthperm_factoradic")([0, 1, 2], 2.0) == lib("nthperm_scan")([0, 1, 2], 2.0)
    assert lib("nthperm_factoradic")([0, 1, 2], 2.0) == (1, 0, 2)


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # a 1-based index: the single permutation of [] is lost
    assert lib("nthperm_onebased_decoy")([], 0) is None
    assert reference([], 0) == ()
    # sorting the items first (Euler 24 sorts its digits) changes the order
    assert lib("nthperm_sorted_decoy")([1, 0], 0) == (0, 1)
    assert reference([1, 0], 0) == (1, 0)


# -- adversarial: large index, duplicates, every index of a small list ------
def test_adversarial_every_index_agrees():
    for items in ([0, 1, 2, 3], [1, 1, 0, 0], ["b", "a", "c", "a"]):
        for n in range(-2, 27):
            assert lib("nthperm_factoradic")(items, n) == reference(items, n)


def test_adversarial_huge_index_is_not_walked():
    items = list(range(25))
    n = 15511210043330985983999999  # 25! - 1: the last permutation
    assert lib("nthperm_factoradic")(items, n) == tuple(reversed(items))
    assert lib("nthperm_factoradic")(items, n + 1) is None


# -- growth: the scan walks n permutations, the factoradic does not ---------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("nthperm_scan"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("nthperm_factoradic"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the factoradic impl
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", "import itertools\n\n\n" + SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library nthperm_factoradic"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["nth_perm"]([0, 1, 2], 3) == (1, 2, 0)
