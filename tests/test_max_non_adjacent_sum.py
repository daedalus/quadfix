"""Tests for max_non_adjacent_sum: best sum with no two picks adjacent."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "max_non_adjacent_sum"
SOURCE_BRANCH = (
    "def best_pick(a):\n"
    "    if len(a) == 0:\n"
    "        return 0\n"
    "    if len(a) == 1:\n"
    "        return a[0] if a[0] > 0 else 0\n"
    "    take = a[0] + best_pick(a[2:])\n"
    "    skip = best_pick(a[1:])\n"
    "    return take if take > skip else skip\n"
)
SOURCE_DP = (
    "def best_pick(a):\n"
    "    n = len(a)\n"
    "    best = [0] * (n + 1)\n"
    "    for i in range(1, n + 1):\n"
    "        take = a[i - 1] + (best[i - 2] if i >= 2 else 0)\n"
    "        skip = best[i - 1]\n"
    "        best[i] = take if take > skip else skip\n"
    "    return best[n]\n"
)
SOURCE_PAIR = (
    "def best_pick(a):\n"
    "    incl = 0\n"
    "    excl = 0\n"
    "    for v in a:\n"
    "        incl, excl = excl + v, incl if incl > excl else excl\n"
    "    return incl if incl > excl else excl\n"
)
SURFACE = {
    "branch": SOURCE_BRANCH,
    "dp": SOURCE_DP,
    "pair": SOURCE_PAIR,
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
    "a, expected",
    [
        ([], 0),  # the empty subset
        ([5], 5),
        ([-5], 0),  # take nothing beats a negative pick
        ([1, 2, 3], 4),  # 1 + 3
        ([2, 7, 9, 3, 1], 12),  # 2 + 9 + 1
        ([5, 9, 6], 11),  # 5 + 6, not the largest element alone
        ([1, 1, 1], 2),  # all equal: every other one
        ([-1, -5, -3], 0),  # all negative
        ([3, 1, 1, 3], 6),  # 3 + 3
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.oracle_max_non_adjacent_sum(a) == expected


# -- edge cases (Rule 29): empty, singleton, all equal, bools ------------------
@pytest.mark.parametrize(
    "a, expected",
    [
        ([], 0),
        ([7], 7),
        ([-7], 0),
        ([4, 4, 4, 4], 8),  # all equal, even length
        ([True, True], 1),  # True == 1: one pick only
        ([True, 2], 2),
        ([0, 0, 0], 0),
    ],
)
def test_edge_cases(a, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", expected), (name, a)


# -- falsification: the largest-first greedy decoy is kept ---------------------
def test_decoy_fails_on_its_counterexample():
    # largest-first takes 9 and blocks both neighbours: 9, but 5 + 6 = 11
    assert lib("max_non_adjacent_sum_greedy_decoy")([5, 9, 6]) == 9
    assert acl.oracle_max_non_adjacent_sum([5, 9, 6]) == 11


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_branching_to_the_pair_dp(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_BRANCH, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library max_non_adjacent_sum_pair"
    namespace = namespace_of(out.read_text())
    assert namespace["best_pick"]([2, 7, 9, 3, 1]) == 12
    assert namespace["best_pick"]([]) == 0
    assert namespace["best_pick"]([-5]) == 0
    assert namespace["best_pick"]([5, 9, 6]) == 11


# -- growth: endings scan is quadratic, the pair sweep is linear ------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("max_non_adjacent_sum_scan"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("max_non_adjacent_sum_pair"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
