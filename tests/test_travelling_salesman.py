"""Tests for travelling_salesman: Held-Karp over node subsets instead of every tour."""

from __future__ import annotations

import argparse
import functools
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "travelling_salesman"
SURFACE = (
    "def tsp(graph):\n"
    "    import itertools\n"
    "    if not graph:\n"
    "        return 0\n"
    "    best = float('inf')\n"
    "    for order in itertools.permutations(range(1, len(graph))):\n"
    "        length = 0\n"
    "        k = 0\n"
    "        for j in order:\n"
    "            length += graph[k][j]\n"
    "            k = j\n"
    "        length += graph[k][0]\n"
    "        best = min(best, length)\n"
    "    return best\n"
)
BACKTRACK = (
    "def tour(d):\n"
    "    if not d:\n"
    "        return 0\n"
    "    def visit(at, left):\n"
    "        if not left:\n"
    "            return d[at][0]\n"
    "        return min(d[at][j] + visit(j, left - {j}) for j in left)\n"
    "    return visit(0, frozenset(range(1, len(d))))\n"
)


def reference(dist):
    """Top-down over the set of nodes still to visit, as a bitmask (Rule 27): no permutations."""
    if not dist:
        return 0

    @functools.cache
    def finish(at, left):
        if not left:
            return dist[at][0]
        nodes = [j for j in range(len(dist)) if left >> j & 1]
        return min(dist[at][j] + finish(j, left ^ (1 << j)) for j in nodes)

    return finish(0, (1 << len(dist)) - 2)


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def ring(n):
    """One free directed cycle 0 -> 1 -> ... -> 0, every other step costs 1."""
    return [[0 if j == (i + 1) % n else 1 for j in range(n)] for i in range(n)]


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


def test_spec_cases_reach_the_subset_table():
    # below 7 nodes the replacement is the scan: some case must be larger
    assert any(len(args[0]) >= 7 for args, _want in acl.SPECS[SPEC].iter_cases())


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    ([], 0),
    ([[0]], 0),
    ([[5]], 5),  # one node: the step from it to itself
    ([[0, 3], [4, 0]], 7),  # there and back
    ([[0, 1, 9], [9, 0, 1], [1, 9, 0]], 3),  # one way round only
    ([[0, 10, 15, 20], [10, 0, 35, 25], [15, 35, 0, 30], [20, 25, 30, 0]], 80),  # 0-1-3-2-0
    (ring(8), 0),
    ([[1] * 9 for _ in range(9)], 9),  # all equal: one step per node
]


@pytest.mark.parametrize("dist, want", HAND)
def test_values_by_hand(dist, want):
    assert acl.SPECS[SPEC].oracle(dist) == want
    assert reference(dist) == want
    assert lib("tsp_held_karp")(dist) == want


# -- edge cases (Rule 29) ----------------------------------------------------
def with_cell(value):
    """An 8-node ring with one other cell: large enough for the subset table."""
    dist = ring(8)
    dist[0][1] = value
    return dist


@pytest.mark.parametrize(
    "dist",
    [
        [[True]],  # 1 == True
        with_cell(True),
        with_cell(-3),
        with_cell(0.1),  # floats: the guarded scan, same rounding
        with_cell(float("inf")),
        with_cell(float("nan")),
        with_cell("x"),  # TypeError either way
        [[1, 2]],  # not square: the guarded scan
        [[1], [2]],
        ring(8)[:-1] + [[0]],  # a short row: IndexError either way
    ],
)
def test_edge_cases_match_the_scan(dist):
    # repr: nan != nan
    expected = repr(acl.run_safe(lib("tsp_scan"), acl.copy_args((dist,))))
    assert repr(acl.run_safe(lib("tsp_held_karp"), acl.copy_args((dist,)))) == expected


def test_input_is_left_unchanged():
    dist = ring(8)
    lib("tsp_held_karp")(dist)
    assert dist == ring(8)


# -- falsification: minimal counterexamples ----------------------------------
def test_decoys_fail_on_their_counterexamples():
    # nearest neighbour takes 0 -> 1 (a tie) and pays 1 to come home from 2
    dist = [[0, 0, 0], [0, 0, 0], [1, 0, 0]]
    assert lib("tsp_nearest_decoy")(dist) == 1
    assert reference(dist) == 0
    # the way home left out: a path, not a tour
    dist = [[0, 0], [1, 0]]
    assert lib("tsp_open_path_decoy")(dist) == 0
    assert reference(dist) == 1


# -- adversarial: an int subclass, huge ints, seeded asymmetric matrices -----
class Odd(int):
    def __radd__(self, other):
        return int(self) + int(other) + 1


def test_adversarial_int_subclass_and_seeded_matrices():
    dist = with_cell(Odd(0))
    assert lib("tsp_held_karp")(dist) == lib("tsp_scan")(dist)
    rng = random.Random(7)
    for n in range(12):
        for _ in range(5):
            pool = (0, 1, -1, 7, -20, 10**30)
            dist = [[rng.choice(pool) for _ in range(n)] for _ in range(n)]
            assert lib("tsp_held_karp")(dist) == reference(dist), dist


# -- growth: (d-1)! tours against 2^d subsets, d = log2 of the size ---------
def test_growth_slow_steep_fast_flat():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("tsp_scan"), spec, [50, 100, 200])
    fast = measure_growth(lib("tsp_held_karp"), spec, [50, 100, 200])
    assert slow.slope > 2
    assert fast.slope < slow.slope - 0.5


# -- wiring: --run identifies the surface forms and splices Held-Karp in ----
def test_backtracking_is_identified():
    ns: dict = {}
    exec(compile(BACKTRACK, "backtrack", "exec"), ns)  # noqa: S102
    assert acl.identify(ns["tour"], 3_000_000)[0] == SPEC


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library tsp_held_karp"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["tsp"](ring(8)) == 0
    assert ns["tsp"]([[0, 3], [4, 0]]) == 7
