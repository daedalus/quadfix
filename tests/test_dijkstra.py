"""Tests for dijkstra: the heap frontier instead of a quadratic min scan."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "dijkstra"
SURFACE = (
    "def shortest(adj):\n"
    "    n = len(adj)\n"
    "    dist = [-1] * n\n"
    "    if not n:\n"
    "        return dist\n"
    "    dist[0] = 0\n"
    "    done = [False] * n\n"
    "    while True:\n"
    "        u = -1\n"
    "        for v in range(n):\n"
    "            if not done[v] and dist[v] >= 0 and (u < 0 or dist[v] < dist[u]):\n"
    "                u = v\n"
    "        if u < 0:\n"
    "            return dist\n"
    "        done[u] = True\n"
    "        for v, w in adj[u]:\n"
    "            if dist[v] < 0 or dist[u] + w < dist[v]:\n"
    "                dist[v] = dist[u] + w\n"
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
            for v, w in adj[u]:
                if dist[v] is None or dist[u] + w < dist[v]:
                    dist[v] = dist[u] + w
    return [-1 if d is None else d for d in dist]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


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
    ([[[1, 5]], []], [0, 5]),
    ([[[1, 1]], [[2, 1]], []], [0, 1, 2]),
    ([[[1, 10], [2, 1]], [], [[1, 1]]], [0, 2, 1]),  # through 2 beats the direct edge
    ([[[1, 1]], []], [0, 1]),
    ([[], [[0, 1]]], [0, -1]),  # node 1 is unreachable from 0
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("dijkstra_heap")(adj) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # finalised when pushed: node 1 is set at 5 and never relaxed to 2
    adj = [[[1, 5], [2, 1]], [], [[1, 1]]]
    assert lib("dijkstra_push_decoy")(adj) == [0, 5, 1]
    assert reference(adj) == [0, 2, 1]
    # the edge weight is read as the node index
    assert lib("dijkstra_noweight_decoy")([[[1, 5]], []]) == [0, 1]
    assert reference([[[1, 5]], []]) == [0, 5]


# -- adversarial: a chain, a star, dense edges, a long input ------------------
@pytest.mark.parametrize(
    "adj",
    [
        [[[i + 1, 1]] for i in range(99)] + [[]],
        [[[i, i % 7 + 1] for i in range(1, 100)]] + [[] for _ in range(99)],
        [[[j, (i + j) % 9] for j in range(20)] for i in range(20)],
        [[[i, 100] for i in range(1, 50)]] + [[[i, 1]] for i in range(50)],
    ],
)
def test_adversarial_inputs(adj):
    assert lib("dijkstra_heap")(adj) == reference(adj)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[50, 100, 200],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library dijkstra_heap"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["shortest"]([[[1, 1]], [[2, 1]], []]) == [0, 1, 2]
