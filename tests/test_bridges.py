"""Tests for bridges: one low-link pass instead of a connectivity check per edge."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "bridges"
SURFACE = (
    "def cut_edges(adj):\n"
    "    out = []\n"
    "    for u in range(len(adj)):\n"
    "        for v in adj[u]:\n"
    "            if u >= v:\n"
    "                continue\n"
    "            seen = {u}\n"
    "            stack = [u]\n"
    "            while stack:\n"
    "                x = stack.pop()\n"
    "                for w in adj[x]:\n"
    "                    if (x == u and w == v) or (x == v and w == u):\n"
    "                        continue\n"
    "                    if w not in seen:\n"
    "                        seen.add(w)\n"
    "                        stack.append(w)\n"
    "            if v not in seen:\n"
    "                out.append([u, v])\n"
    "    return out\n"
)


def reference(adj):
    """Union-find without each edge, independent of the oracle (Rule 27)."""
    edges = sorted({(min(u, v), max(u, v)) for u in range(len(adj)) for v in adj[u]})
    out = []
    for u, v in edges:
        if u == v:
            continue
        parent = list(range(len(adj)))

        def find(x, parent=parent):
            while parent[x] != x:
                x = parent[x]
            return x

        for a, b in edges:
            if (a, b) != (u, v):
                parent[find(a)] = find(b)
        if find(u) != find(v):
            out.append([u, v])
    return out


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
    ([[]], []),
    ([[0]], []),  # a self-loop is never a bridge
    ([[1], [0]], [[0, 1]]),
    ([[1], [0, 2], [1]], [[0, 1], [1, 2]]),  # a path
    ([[1, 2], [0, 2], [0, 1]], []),  # a triangle
    ([[1, 2, 3], [0], [0], [0]], [[0, 1], [0, 2], [0, 3]]),  # a star
    # two triangles joined by one edge: only 2-3 is a bridge
    ([[1, 2], [0, 2], [0, 1, 3], [2, 4, 5], [3, 5], [3, 4]], [[2, 3]]),
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("bridges_tarjan")(adj) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "adj",
    [
        [],
        [[]],
        [[1], []],  # one row missing the reverse
        [[1, 2], [0], [0]],
        [[2], [2], [0, 1]],
    ],
)
def test_edge_cases_match_oracle(adj):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((adj,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # no back-edge update: a triangle's every edge looks like a bridge
    assert lib("bridges_noback_decoy")([[1, 2], [0, 2], [0, 1]]) == [[0, 1], [1, 2]]
    assert acl.SPECS[SPEC].oracle([[1, 2], [0, 2], [0, 1]]) == []
    # a path's edges do not join two degree-1 ends
    assert lib("bridges_degree_decoy")([[1], [0, 2], [1]]) == []
    assert acl.SPECS[SPEC].oracle([[1], [0, 2], [1]]) == [[0, 1], [1, 2]]


# -- growth: the connectivity rescan is quadratic, the low-link pass is not -
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("bridges_rescan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("bridges_tarjan"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the low-link pass --
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library bridges_tarjan"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["cut_edges"]([[1], [0, 2], [1]]) == [[0, 1], [1, 2]]
