"""Tests for strongly_connected_components: one DFS pass instead of a BFS per node."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "strongly_connected_components"
SURFACE = (
    "def components(adj):\n"
    "    reverse = [[] for _ in adj]\n"
    "    for u in range(len(adj)):\n"
    "        for v in adj[u]:\n"
    "            reverse[v].append(u)\n"
    "    labels = []\n"
    "    for u in range(len(adj)):\n"
    "        both = set()\n"
    "        for graph in (adj, reverse):\n"
    "            seen = {u}\n"
    "            queue = [u]\n"
    "            for x in queue:\n"
    "                for v in graph[x]:\n"
    "                    if v not in seen:\n"
    "                        seen.add(v)\n"
    "                        queue.append(v)\n"
    "            both = seen if not both else both & seen\n"
    "        labels.append(min(both))\n"
    "    return labels\n"
)


def reference(adj):
    """Mutual reachability from a bitset closure, independent of the oracle (Rule 27)."""
    n = len(adj)
    reach = [(1 << u) | sum(1 << v for v in adj[u]) for u in range(n)]
    while True:
        updated = []
        for u in range(n):
            mask = reach[u]
            m = mask
            while m:
                low = m & -m
                mask |= reach[low.bit_length() - 1]
                m ^= low
            updated.append(mask)
        if updated == reach:
            break
        reach = updated
    return [min(v for v in range(n) if reach[u] >> v & 1 and reach[v] >> u & 1) for u in range(n)]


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
    ([], []),
    ([[0]], [0]),  # a self-loop is a component
    ([[1], [0]], [0, 0]),
    ([[1], [2], [0]], [0, 0, 0]),  # one 3-cycle
    ([[1], [2], []], [0, 1, 2]),  # a chain
    ([[1], [0], [0]], [0, 0, 2]),  # 2 reaches the cycle but not back
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("scc_kosaraju")(adj) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "adj",
    [
        [],
        [[]],
        [[], []],
        [[1], []],
        [[0, 1], [0]],
        [[1, 0], [0, 1]],
        [[0], [1, 2], [2]],
        [[1], [2], [0], [0]],
    ],
)
def test_edge_cases_match_oracle(adj):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((adj,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # forward reachability: 2 reaches 0, but 0 cannot reach 2 back
    assert lib("scc_forward_decoy")([[1], [0], [0]]) == [0, 0, 0]
    assert acl.SPECS[SPEC].oracle([[1], [0], [0]]) == [0, 0, 2]
    # every node its own component
    assert lib("scc_self_decoy")([[1], [0]]) == [0, 1]
    assert acl.SPECS[SPEC].oracle([[1], [0]]) == [0, 0]


# -- growth: the per-node BFS is quadratic, the DFS pass is not ------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("scc_reach"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("scc_kosaraju"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DFS pass ------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library scc_kosaraju"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["components"]([[1], [0], [0]]) == [0, 0, 2]
