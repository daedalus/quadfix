"""Tests for longest_dag_path: the all-paths walk against the topological DP."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "longest_dag_path"
SURFACE = (
    "def walk_longest(adj):\n"
    "    best = 0\n"
    "    for start in range(len(adj)):\n"
    "        stack = [(start, [start])]\n"
    "        while stack:\n"
    "            node, path = stack.pop()\n"
    "            if len(path) - 1 > best:\n"
    "                best = len(path) - 1\n"
    "            for nxt in adj[node]:\n"
    "                if nxt not in path:\n"
    "                    stack.append((nxt, path + [nxt]))\n"
    "    return best\n"
)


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
        time_sizes=[250, 500, 1000],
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
    ([[]], 0),
    ([[1], []], 1),  # 0 -> 1
    ([[1, 2], [], []], 1),  # two edges from 0, no chain
    ([[1, 2], [2], []], 2),  # 0 -> 1 -> 2 beside 0 -> 2
    ([[1], [2], [3], []], 3),  # a chain
    ([[3], [3], [3], []], 1),  # three ends into one sink
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    for name in impls(False):
        assert lib(name)(adj) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("adj", [[[]], [[], []], [[1], []]])
def test_edge_cases_match_the_walk(adj):
    expected = acl.run_safe(lib("ldp_paths"), (adj,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # BFS levels: the shortest path from the source, not the longest
    spread = [[1, 2], [2], []]
    assert lib("ldp_bfs_decoy")(spread) == 1
    assert acl.SPECS[SPEC].oracle(spread) == 2
    # nodes counted instead of edges
    assert lib("ldp_nodes_decoy")([[1], []]) == 2
    assert acl.SPECS[SPEC].oracle([[1], []]) == 1


# -- adversarial: random DAGs against the oracle ------------------------------
def test_adversarial_random_dags():
    fast = lib("ldp_topo")
    rng = random.Random(99)
    for _ in range(300):
        n = rng.randint(0, 7)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.4:
                    adj[u].append(v)
        assert fast(adj) == acl.SPECS[SPEC].oracle(adj), adj


# -- growth: the all-paths walk against the topological DP -------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("ldp_paths"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("ldp_topo"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DP -------------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library ldp_topo"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["walk_longest"]([[1, 2], [2], []]) == 2
    assert ns["walk_longest"]([[1], [2], [3], []]) == 3
