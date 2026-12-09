"""Tests for optimal_merge_cost: Huffman merge cost of the file sizes."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl
from quadfix.common import lists
from quadfix.growth import measure_growth
from quadfix.specs import OPTIMAL_MERGE_MAX_FILES, optimal_merge_cost_cases

SPEC = "optimal_merge_cost"
SOURCE_SCAN = (
    "def cost(files):\n"
    "    sizes = list(files)\n"
    "    total = 0\n"
    "    while len(sizes) > 1:\n"
    "        temp = 0\n"
    "        for _ in range(2):\n"
    "            mi = 0\n"
    "            for i in range(1, len(sizes)):\n"
    "                if sizes[i] < sizes[mi]:\n"
    "                    mi = i\n"
    "            temp += sizes[mi]\n"
    "            sizes.pop(mi)\n"
    "        sizes.append(temp)\n"
    "        total += temp\n"
    "    return total\n"
)
SOURCE_HEAP = (
    "def cost(files):\n"
    "    import heapq\n"
    "    h = list(files)\n"
    "    heapq.heapify(h)\n"
    "    total = 0\n"
    "    while len(h) > 1:\n"
    "        m = heapq.heappop(h) + heapq.heappop(h)\n"
    "        total += m\n"
    "        heapq.heappush(h, m)\n"
    "    return total\n"
)
SOURCE_SORTPOP = (
    "def cost(files):\n"
    "    sizes = list(files)\n"
    "    total = 0\n"
    "    while len(sizes) > 1:\n"
    "        sizes.sort()\n"
    "        m = sizes.pop(0) + sizes.pop(0)\n"
    "        total += m\n"
    "        sizes.append(m)\n"
    "    return total\n"
)
SURFACE = {
    "scan": SOURCE_SCAN,
    "heap": SOURCE_HEAP,
    "sortpop": SOURCE_SORTPOP,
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
    "files, expected",
    [
        ([], 0),
        ([5], 0),  # nothing to merge
        ([2, 3, 4], 14),  # 2+3=5, 5+4=9
        ([1, 2, 3, 4], 19),  # 1+2=3, 3+3=6, 6+4=10
        ([8, 8, 8, 8, 8], 96),
        ([5, 10, 20, 30, 30], 205),
        ([1, 1, 1], 5),  # 1+1=2, 2+1=3
        ([0, 0], 0),
    ],
)
def test_oracle_values_by_hand(files, expected):
    assert acl.oracle_optimal_merge_cost(files) == expected


# -- oracle vs every-pair brute force, written here (Rule 27) -----------------
def _brute_merge_cost(files):
    # tries every index pair as the first merge, duplicates included
    if len(files) <= 1:
        return 0
    costs = []
    for i, j in itertools.combinations(range(len(files)), 2):
        rest = [x for k, x in enumerate(files) if k not in (i, j)]
        costs.append(files[i] + files[j] + _brute_merge_cost([*rest, files[i] + files[j]]))
    return min(costs)


def test_brute_force_control_agrees_with_itself():
    # control first (Rule 19): the reference must agree with itself
    for files in lists((0, 1, 2), 0, 5):
        assert _brute_merge_cost(list(files)) == _brute_merge_cost(list(files))


@pytest.mark.parametrize("alphabet", [(0, 1, 2), (3, 3, 7), (True, 1, 2)])
def test_oracle_matches_brute_force_on_duplicates(alphabet):
    # adversarial: repeated sizes, zeros, True == 1 stress the equal-pair skip
    for files in lists(alphabet, 0, 5):
        assert acl.oracle_optimal_merge_cost(list(files)) == _brute_merge_cost(list(files)), files


def test_random_cases_stay_tractable():
    # falsification: the exhaustive oracle explodes past the cap (12 files: ~1.3 s each)
    cases = optimal_merge_cost_cases(random.Random(1234))
    assert max(len(files) for (files,) in cases) <= OPTIMAL_MERGE_MAX_FILES
    assert any(len(files) == OPTIMAL_MERGE_MAX_FILES for (files,) in cases)


# -- edge cases (Rule 29): empty, singleton, all equal, bools, no mutation ---
@pytest.mark.parametrize(
    "files, expected",
    [
        ([], 0),
        ([9], 0),
        ([3, 3, 3], 15),  # all equal: merge 3+3=6, then 6+3=9
        ([True, True], 2),
        ([0, 5], 5),
    ],
)
def test_edge_cases(files, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(files),)) == ("ok", expected), (name, files)


def test_library_impls_do_not_mutate_the_input():
    files = [4, 1, 3]
    for name in impls(False):
        lib(name)(files)
        assert files == [4, 1, 3], name


# -- falsification: the given-order pairwise decoy is kept ---------------------
def test_decoy_fails_on_its_counterexample():
    # pairwise rounds merge (1+2) and (3+4) first: 3 + 7 + 10 = 20, not 19
    assert lib("optimal_merge_cost_in_order_decoy")([1, 2, 3, 4]) == 20
    assert acl.oracle_optimal_merge_cost([1, 2, 3, 4]) == 19


# -- wiring: --run identifies every user form ------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "cost")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_the_heap(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library optimal_merge_cost_heap"
    namespace = namespace_of(out.read_text())
    assert namespace["cost"]([1, 2, 3, 4]) == 19
    assert namespace["cost"]([8, 8, 8, 8, 8]) == 96
    assert namespace["cost"]([]) == 0


# -- growth: two-min scan is quadratic, the heap is linear ------------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("optimal_merge_cost_scan"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("optimal_merge_cost_heap"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
