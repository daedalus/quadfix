"""Tests for connected_components: union-find replaces quick-find."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "connected_components"
SURFACE = (
    "def merge_groups(n, pairs):\n"
    "    group = list(range(n))\n"
    "    for a, b in pairs:\n"
    "        ga, gb = group[a], group[b]\n"
    "        if ga == gb:\n"
    "            continue\n"
    "        lo, hi = (ga, gb) if ga < gb else (gb, ga)\n"
    "        for i in range(n):\n"
    "            if group[i] == hi:\n"
    "                group[i] = lo\n"
    "    return group\n"
)


def reference(n, edges):
    """Smallest reachable node per node, by min propagation until no edge changes."""
    low = list(range(n))
    changed = True
    while changed:
        changed = False
        for a, b in edges:
            m = min(low[a], low[b])
            if low[a] != m:
                low[a] = m
                changed = True
            if low[b] != m:
                low[b] = m
                changed = True
    return low


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_control_the_reference_agrees_with_the_oracle():
    for n, edges in [(0, []), (4, [[0, 1], [2, 3]]), (5, [[4, 3], [3, 1]])]:
        assert reference(n, edges) == acl.SPECS[SPEC].oracle(n, edges)


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    (0, [], []),
    (3, [], [0, 1, 2]),  # no edge: every node is its own component
    (4, [[0, 1], [2, 3]], [0, 0, 2, 2]),
    (4, [[0, 1], [1, 2], [2, 3]], [0, 0, 0, 0]),  # a path links all four
    (3, [[0, 1], [1, 0]], [0, 0, 2]),  # a repeated edge, both directions
    (3, [[2, 2]], [0, 1, 2]),  # a self loop links nothing new
    (5, [[4, 3], [3, 1]], [0, 1, 2, 1, 1]),  # labels are the smallest node, not the first seen
    (2, [[1, 0]], [0, 0]),  # the union keeps the smaller label
]


@pytest.mark.parametrize("n, edges, want", HAND)
def test_values_by_hand(n, edges, want):
    assert acl.SPECS[SPEC].oracle(n, edges) == want
    assert reference(n, edges) == want
    assert lib("components_unionfind")(n, [list(e) for e in edges]) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # b takes a's label, the rest of b's set keeps theirs
    assert lib("components_nofind_decoy")(2, [[1, 0]]) == [1, 1]
    assert reference(2, [[1, 0]]) == [0, 0]
    # the component labelled by its last node, not its smallest
    assert lib("components_lastlabel_decoy")(2, [[0, 1]]) == [1, 1]
    assert reference(2, [[0, 1]]) == [0, 0]
    # raw union-find roots, not the smallest node of the component
    assert lib("components_rawroot_decoy")(2, [[1, 0]]) == [1, 1]
    assert reference(2, [[1, 0]]) == [0, 0]


# -- adversarial: long chains, stars, repeats, bool ends, isolated nodes -------
@pytest.mark.parametrize(
    "n, edges",
    [
        (2000, [[i, i + 1] for i in range(1999)]),  # a long path: no recursion limit
        (1000, [[0, i] for i in range(1, 1000)]),  # a star
        (500, [[i, i + 1] for i in range(499)] * 2),  # every edge twice
        (2, [[True, 0]]),  # True indexes like 1
        (50, [[49 - i, 49 - i - 1] for i in range(49)]),  # descending edges
        (100, [[i, 99 - i] for i in range(100)]),  # one big component
    ],
)
def test_adversarial_inputs(n, edges):
    want = reference(n, edges)
    for name in impls(False):
        assert lib(name)(n, [list(e) for e in edges]) == want, name


def test_oracle_ignores_edges_outside_the_nodes():
    # documented precondition: an end outside 0..n-1 is ignored (the library
    # impls index by it, and only in-range edges are ever generated)
    assert acl.SPECS[SPEC].oracle(2, [[0, 5], [-1, 1]]) == [0, 1]


# -- growth: quick-find is quadratic, union-find near-linear -------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("components_quickfind"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("components_unionfind"), spec, [50, 100, 200])
    assert slow.slope > 1.5, slow
    assert fast.slope < 1.5, fast


# -- wiring: the surface form is identified and rewritten ----------------------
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
    assert dyn["replacement"]["origin"] == "library components_unionfind"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["merge_groups"](5, [[4, 3], [3, 1]]) == [0, 1, 2, 1, 1]
