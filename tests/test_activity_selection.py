"""Tests for activity_selection: max number of pairwise non-overlapping activities."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "activity_selection"
# (the include/skip recursion needs a nested helper, which target loading
# skips by design: "only module-level functions are executed")
SOURCE_GREEDY = (
    "def count(activities):\n"
    "    total = 0\n"
    "    last = None\n"
    "    for s, f in sorted(activities, key=lambda a: a[1]):\n"
    "        if last is None or s >= last:\n"
    "            total += 1\n"
    "            last = f\n"
    "    return total\n"
)
SOURCE_DP = (
    "def count(activities):\n"
    "    acts = sorted(activities, key=lambda a: a[1])\n"
    "    n = len(acts)\n"
    "    best = [0] * (n + 1)\n"
    "    for j in range(n):\n"
    "        take = 1\n"
    "        for i in range(j):\n"
    "            if acts[i][1] <= acts[j][0] and best[i + 1] + 1 > take:\n"
    "                take = best[i + 1] + 1\n"
    "        best[j + 1] = take if take > best[j] else best[j]\n"
    "    return best[n]\n"
)
SURFACE = {
    "greedy": SOURCE_GREEDY,
    "dp": SOURCE_DP,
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
    "activities, expected",
    [
        ([], 0),
        ([[0, 10]], 1),
        ([[0, 10], [1, 2], [3, 4]], 2),  # the two short ones, not the long one
        ([[1, 2], [2, 3], [3, 4]], 3),  # touching activities are compatible
        ([[1, 2], [1, 2]], 1),  # duplicates overlap
        ([[1, 3], [2, 5], [3, 9], [6, 8]], 2),  # (1,3) + (3,9)... or (1,3)+(6,8)
        ([[0, 6], [1, 4], [3, 5], [5, 7], [5, 9], [8, 9]], 3),  # (1,4),(5,7),(8,9)
        ([[5, 9], [1, 2], [3, 4], [0, 6]], 3),  # input order does not matter
    ],
)
def test_oracle_values_by_hand(activities, expected):
    assert acl.oracle_activity_selection(activities) == expected


# -- edge cases (Rule 29): empty, single, touching, zero-length --------------
@pytest.mark.parametrize(
    "activities, expected",
    [
        ([], 0),
        ([[3, 7]], 1),
        ([[1, 2], [2, 3]], 2),  # touching at a point
        ([[2, 2], [2, 3]], 2),  # zero-length activity overlaps nothing
        ([[-2, -1], [0, 1]], 2),  # negative times
        ([[1, 2], [1, 2], [1, 2]], 1),  # all equal
    ],
)
def test_edge_cases(activities, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (activities,)) == ("ok", expected), (name, activities)


# -- falsification: the earliest-start decoy is kept for a counterexample -----
def test_decoy_fails_on_its_counterexample():
    # earliest start first takes (0, 10) and blocks both short activities
    assert lib("activity_selection_earliest_start_decoy")([[0, 10], [1, 2], [3, 4]]) == 1
    assert acl.oracle_activity_selection([[0, 10], [1, 2], [3, 4]]) == 2


def test_spec_cases_stay_in_domain():
    # every activity has start < finish: the oracle and the surface forms live there
    ex, rd = acl.SPECS[SPEC].cases()
    assert all(s < f for args, _expected in ex for s, f in args[0])
    assert all(s < f for args, _expected in rd for s, f in args[0])


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_dp_to_the_greedy(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_DP, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library activity_selection_greedy"
    namespace = namespace_of(out.read_text())
    assert namespace["count"]([[0, 10], [1, 2], [3, 4]]) == 2
    assert namespace["count"]([]) == 0
    assert namespace["count"]([[1, 2], [2, 3]]) == 2


# -- growth: include/skip recursion is quadratic on the worst shape, greedy linear
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("activity_selection_rec"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("activity_selection_greedy"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
