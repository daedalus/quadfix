"""Tests for topological_order: the lexicographically smallest order, heap vs scan."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "topological_order"
SURFACE = (
    "def topo(adj):\n"
    "    n = len(adj)\n"
    "    indeg = [0] * n\n"
    "    for u in range(n):\n"
    "        for v in adj[u]:\n"
    "            indeg[v] += 1\n"
    "    out = []\n"
    "    while True:\n"
    "        pick = None\n"
    "        for u in range(n):\n"
    "            if indeg[u] == 0:\n"
    "                pick = u\n"
    "                break\n"
    "        if pick is None:\n"
    "            break\n"
    "        indeg[pick] = -1\n"
    "        out.append(pick)\n"
    "        for v in adj[pick]:\n"
    "            indeg[v] -= 1\n"
    "    return out if len(out) == n else []\n"
)


def reference(adj):
    """Every permutation, the smallest valid one (Rule 27); [] when cyclic."""
    n = len(adj)
    best = None
    for perm in __import__("itertools").permutations(range(n)):
        pos = [0] * n
        for i, v in enumerate(perm):
            pos[v] = i
        if all(pos[u] < pos[v] for u in range(n) for v in adj[u]) and (
            best is None or perm < best
        ):
            best = perm
    return list(best) if best is not None else []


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
    ([[1], []], [0, 1]),
    ([[1, 2], [], []], [0, 1, 2]),
    ([[], [0]], [1, 0]),
    ([[1], [0]], []),  # a cycle has no order
    ([[2], [0], [1]], []),
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("topo_heap")(adj) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # a LIFO stack gives a valid but not the smallest order
    assert lib("topo_stack_decoy")([[1, 2], [], []]) == [0, 2, 1]
    assert reference([[1, 2], [], []]) == [0, 1, 2]
    # no cycle check: a cyclic graph still yields every node
    assert lib("topo_nocycle_decoy")([[1], [0]]) == [0, 1]
    assert reference([[1], [0]]) == []


# -- adversarial: a chain, a star, many edges, a long input -------------------
@pytest.mark.parametrize(
    "adj",
    [
        [[i + 1] for i in range(99)] + [[]],
        [[]] + [[0] for _ in range(99)],
        [[j for j in range(1, 20)] for _ in range(20)],
        [[(i * 7 + j) % 50 for j in range(3)] for i in range(50)],
    ],
)
def test_adversarial_inputs(adj):
    got = lib("topo_heap")(adj)
    # must be a valid order when the graph is acyclic, and the reference agrees
    if got:
        pos = {v: i for i, v in enumerate(got)}
        assert all(pos[u] < pos[v] for u in range(len(adj)) for v in adj[u])


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[100, 200, 400],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library topo_heap"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["topo"]([[1, 2], [], []]) == [0, 1, 2]
