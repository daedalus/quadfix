"""Tests for bfs_distances: one deque BFS instead of a relaxation fixpoint."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "bfs_distances"
SOURCE = (
    "def distances(adj):\n"
    "    n = len(adj)\n"
    "    dist = [-1] * n\n"
    "    if not n:\n"
    "        return dist\n"
    "    dist[0] = 0\n"
    "    changed = True\n"
    "    while changed:\n"
    "        changed = False\n"
    "        for u in range(n):\n"
    "            if dist[u] < 0:\n"
    "                continue\n"
    "            for v in adj[u]:\n"
    "                if dist[v] < 0 or dist[u] + 1 < dist[v]:\n"
    "                    dist[v] = dist[u] + 1\n"
    "                    changed = True\n"
    "    return dist\n"
)


def reference(adj):
    """Bellman-Ford relaxation to a fixed point (Rule 27)."""
    n = len(adj)
    dist = [None] * n
    if n:
        dist[0] = 0
    for _ in range(n):
        for u in range(n):
            if dist[u] is None:
                continue
            for v in adj[u]:
                if dist[v] is None or dist[u] + 1 < dist[v]:
                    dist[v] = dist[u] + 1
    return [-1 if d is None else d for d in dist]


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
        time_sizes=[500, 1000, 2000],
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


HAND = [
    ([], []),
    ([[]], [0]),
    ([[1], []], [0, 1]),
    ([[2, 1], [], []], [0, 1, 1]),  # direct edges from 0
    ([[1, 2], [2], [1], []], [0, 1, 1, -1]),  # node 3 isolated
    ([[1, 3], [2], [3], []], [0, 1, 2, 1]),  # direct edge beats a longer path
    ([[1], [], [3], [4], []], [0, 1, -1, -1, -1]),  # unreachable component
    ([[1, 1], [2], []], [0, 1, 2]),  # duplicate successors
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    for name in impls(False):
        assert lib(name)(adj) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "adj",
    [
        [],
        [[]],
        [[], []],
        [[1], [0]],  # 2-cycle
        [[1], [2], [0]],  # 3-cycle
        [[1, 2, 3], [], [], []],  # star
        [[0], []],  # self loop on 0
        [[1], [1]],  # self loop on 1
        [[], [0]],  # edge from unreachable node to 0
    ],
)
def test_edge_cases_match_oracle(adj):
    expected = acl.SPECS[SPEC].oracle(adj)
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, adj",
    [
        # DFS first-seen depth takes the longer path first: 5 is reached in 3
        # edges instead of 2
        ("bfs_distances_dfs_decoy", [[2, 1], [4], [5], [], [5], []]),
        # unreachable nodes keep 0 instead of -1
        ("bfs_distances_zero_decoy", [[1], [], []]),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, adj):
    assert lib(decoy)(adj) != acl.SPECS[SPEC].oracle(adj)


# -- adversarial: long chains, stars, dense edges, disconnected pieces -------
@pytest.mark.parametrize(
    "adj",
    [
        [[i + 1] for i in range(99)] + [[]],
        [[0, 1, 2, 3], [2], [3], []],
        [[j for j in range(5)] for _ in range(5)],
        [[] for _ in range(50)],
        [[i] for i in range(50)] + [[]],  # each node only points at itself
    ],
)
def test_adversarial_inputs(adj):
    expected = reference(adj)
    for name in impls(False):
        assert lib(name)(adj) == expected, name


# -- growth: the fixpoint is quadratic, the BFS is linear --------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("bfs_distances_relax"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("bfs_distances_deque"), spec, [50, 100, 200])
    assert slow.slope > 1.5, slow
    assert fast.slope < 1.5, fast


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library bfs_distances_deque"
    assert out.exists()
    ns: dict = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)  # noqa: S102
    assert ns["distances"]([[1, 3], [2], [3], []]) == [0, 1, 2, 1]
    assert ns["distances"]([]) == []


# -- --prove: nested adjacency lists are outside the prover -------------------
def test_prove_reports_unsupported_not_vacuous():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    slow = lib("bfs_distances_relax")
    assert acl.prove_equivalent(slow, lib("bfs_distances_deque"), domain, 3).status == "unsupported"
