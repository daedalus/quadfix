"""Tests for subset_sum_counts: a count DP over sums instead of every subset."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "subset_sum_counts"
SURFACE = (
    "def sum_counts(items):\n"
    "    counts = [0] * (sum(items) + 1)\n"
    "    for k in range(len(items) + 1):\n"
    "        for combo in itertools.combinations(items, k):\n"
    "            counts[sum(combo)] += 1\n"
    "    return counts\n"
)


def reference(items):
    """Grow the list of every subset's sum, item by item, then tally (Rule 27)."""
    sums = [0]
    for x in items:
        sums = sums + [s + x for s in sums]
    return [sums.count(s) for s in range(sum(items) + 1)]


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
        time_sizes=[200, 400, 800],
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
    ([], [1]),  # the empty subset
    ([0], [2]),  # {} and {0} both sum to 0
    ([3], [1, 0, 0, 1]),
    ([1, 1], [1, 2, 1]),  # positions, not values
    ([1, 2, 3], [1, 1, 1, 2, 1, 1, 1]),  # 3 = {3} = {1, 2}
]


@pytest.mark.parametrize("items, want", HAND)
def test_values_by_hand(items, want):
    assert acl.SPECS[SPEC].oracle(items) == want
    assert reference(items) == want
    assert lib("ssc_dp")(items) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("items", [[], [0, 0, 0], [True, 1], [5, 5, 5, 5], [0, 7], [2]])
def test_edge_cases_match_oracle(items):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((items,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (items,)) == ("ok", expected), name


def test_non_int_items_take_the_scan():
    # outside the spec (ints >= 0): str items raise in sum() on both sides
    got = acl.run_safe(lib("ssc_dp"), (["a"],))
    assert got[0] != "ok" and acl.same_behaviour(got, acl.run_safe(lib("ssc_subsets"), (["a"],)))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # reachability instead of counts: {} and {0} collapse to 1
    assert lib("ssc_reachable_decoy")([0]) == [1]
    assert reference([0]) == [2]
    # the inner loop ascending: an item is reused within its own pass
    assert lib("ssc_forward_decoy")([1, 1]) == [1, 2, 3]
    assert reference([1, 1]) == [1, 2, 1]


# -- adversarial: many items, a large total --------------------------------
def test_adversarial_many_items():
    items = [1] * 40  # 2^40 subsets: binomial coefficients
    got = lib("ssc_dp")(items)
    assert got[20] == 137846528820 and got == got[::-1]
    assert lib("ssc_dp")([3, 1, 4, 1, 5, 9, 2, 6]) == reference([3, 1, 4, 1, 5, 9, 2, 6])


# -- growth: the scan visits 2^n subsets, the DP n * total cells ------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("ssc_subsets"), spec, [200, 400, 800])
    fast = acl.measure_growth(lib("ssc_dp"), spec, [200, 400, 800])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DP impl --------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", "import itertools\n\n\n" + SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library ssc_dp"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["sum_counts"]([1, 2, 3]) == [1, 1, 1, 2, 1, 1, 1]
