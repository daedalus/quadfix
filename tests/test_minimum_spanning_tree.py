"""Tests for minimum_spanning_tree: union-find instead of a rescan per Prim step."""

from __future__ import annotations

import argparse
import heapq

import pytest

import quadfix.acl as acl

SPEC = "minimum_spanning_tree"
SURFACE = (
    "def mst(n, edges):\n"
    "    if n <= 1:\n"
    "        return 0\n"
    "    in_tree = [False] * n\n"
    "    in_tree[0] = True\n"
    "    total = 0\n"
    "    for _ in range(n - 1):\n"
    "        best = None\n"
    "        for u, v, w in edges:\n"
    "            if in_tree[u] != in_tree[v]:\n"
    "                if best is None or w < best[0]:\n"
    "                    best = (w, u, v)\n"
    "        if best is None:\n"
    "            return None\n"
    "        w, u, v = best\n"
    "        total += w\n"
    "        in_tree[u] = in_tree[v] = True\n"
    "    return total\n"
)


def reference(n, edges):
    """Prim with a heap, independent of the oracle (Rule 27)."""
    if n <= 1:
        return 0
    graph = [[] for _ in range(n)]
    for u, v, w in edges:
        graph[u].append((w, v))
        graph[v].append((w, u))
    seen = {0}
    heap = list(graph[0])
    heapq.heapify(heap)
    total = 0
    while heap and len(seen) < n:
        w, v = heapq.heappop(heap)
        if v in seen:
            continue
        seen.add(v)
        total += w
        for edge in graph[v]:
            heapq.heappush(heap, edge)
    return total if len(seen) == n else None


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
    (0, [], 0),
    (1, [], 0),
    (2, [[0, 1, 3]], 3),
    (2, [[0, 1, -5]], -5),  # a single negative edge is still the tree
    (3, [[0, 1, 1], [1, 2, 1], [0, 2, 5]], 2),
    (4, [[0, 1, 1], [2, 3, 1]], None),  # disconnected
    (4, [[0, 1, 1], [1, 2, 1], [0, 2, 1], [2, 3, 2]], 4),
]


@pytest.mark.parametrize("n, edges, want", HAND)
def test_values_by_hand(n, edges, want):
    assert acl.SPECS[SPEC].oracle(n, edges) == want
    assert reference(n, edges) == want
    assert lib("mst_kruskal")(n, edges) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        (0, []),
        (1, [[0, 0, 7]]),  # a self-loop is never needed
        (2, [[0, 1, 1], [0, 1, 0]]),  # parallel edges
        (3, [[0, 1, 2], [1, 2, -1], [0, 2, 2]]),
        (3, [[0, 1, 1], [1, 2, 1], [0, 2, 1]]),  # a triangle: two of the three
        (4, [[0, 1, 0], [1, 2, 0], [2, 3, 0], [3, 0, 0]]),  # a zero cycle
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the n - 1 lightest edges: the triangle's three weight-1 edges are a cycle
    triangle = (4, [[0, 1, 1], [1, 2, 1], [0, 2, 1], [2, 3, 2]])
    assert lib("mst_lightest_decoy")(*triangle) == 3
    assert acl.SPECS[SPEC].oracle(*triangle) == 4
    # no disconnection check: it returns the first component's tree
    split = (4, [[0, 1, 1], [2, 3, 1]])
    assert lib("mst_component_decoy")(*split) == 1
    assert acl.SPECS[SPEC].oracle(*split) is None


# -- growth: the per-step rescan is quadratic, Kruskal is not --------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("mst_prim_rescan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("mst_kruskal"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks Kruskal ----------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library mst_kruskal"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["mst"](3, [[0, 1, 1], [1, 2, 1], [0, 2, 5]]) == 2
