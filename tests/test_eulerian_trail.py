"""Tests for eulerian_trail: the parity and connectivity theorem instead of a search."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "eulerian_trail"
SURFACE = (
    "def has_trail(adj):\n"
    "    edges = []\n"
    "    seen = set()\n"
    "    for u in range(len(adj)):\n"
    "        for v in adj[u]:\n"
    "            key = (min(u, v), max(u, v))\n"
    "            if key not in seen:\n"
    "                seen.add(key)\n"
    "                edges.append(key)\n"
    "\n"
    "    def search(at, left):\n"
    "        if not left:\n"
    "            return True\n"
    "        for i in range(len(left)):\n"
    "            u, v = left[i]\n"
    "            if at == u or at == v:\n"
    "                if search(v if at == u else u, left[:i] + left[i + 1 :]):\n"
    "                    return True\n"
    "        return False\n"
    "\n"
    "    starts = {u for edge in edges for u in edge}\n"
    "    return any(search(s, edges) for s in starts) if starts else True\n"
)


def reference(adj):
    """The theorem (0 or 2 odd degrees, nonzero part connected) via union-find (Rule 27)."""
    n = len(adj)
    degree = [0] * n
    for u in range(n):
        for v in adj[u]:
            degree[u] += 2 if u == v else 1
    if sum(1 for d in degree if d % 2) not in (0, 2):
        return False
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for u in range(n):
        for v in adj[u]:
            parent[find(u)] = find(v)
    roots = {find(u) for u in range(n) if degree[u]}
    return len(roots) <= 1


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
    ([], True),  # no edges: the empty trail
    ([[]], True),
    ([[0]], True),  # a lone self-loop
    ([[1, 2], [0, 2], [0, 1]], True),  # a triangle: a circuit
    ([[1], [0, 2], [1]], True),  # a path: two odd ends
    ([[1, 2, 3], [0], [0], [0]], False),  # a star with 3 leaves: four odd
    ([[1], [0], [3], [2]], False),  # two disjoint edges
    ([[1, 2], [0, 2], [0, 1], [4, 5], [3, 5], [3, 4]], False),  # two disjoint triangles
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("euler_parity_connected")(adj) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "adj",
    [
        [],
        [[]],
        [[0, 0]],
        [[1], [0]],
        [[1, 2], [0], [0]],
        [[1, 2], [0, 2], [0, 1, 2]],
    ],
)
def test_edge_cases_match_oracle(adj):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((adj,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # parity only: a triangle plus a lone edge has two odd vertices but no trail
    disjoint = [[1, 2], [0, 2], [0, 1], [4], [3]]
    assert lib("euler_parity_decoy")(disjoint) is True
    assert acl.SPECS[SPEC].oracle(disjoint) is False
    # connectivity only: a star with 3 leaves is connected but has four odd
    star = [[1, 2, 3], [0], [0], [0]]
    assert lib("euler_connected_decoy")(star) is True
    assert acl.SPECS[SPEC].oracle(star) is False


# -- growth: the backtracking search explodes, the theorem check does not --
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("euler_search"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("euler_parity_connected"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the theorem check --
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library euler_parity_connected"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["has_trail"]([[1], [0, 2], [1]]) is True
    assert ns["has_trail"]([[1, 2, 3], [0], [0], [0]]) is False
