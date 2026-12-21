"""Tests for articulation_points: one low-link pass instead of a component recount."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "articulation_points"
SURFACE = (
    "def cut_vertices(adj):\n"
    "    n = len(adj)\n"
    "\n"
    "    def components(skip):\n"
    "        seen = {skip} if skip is not None else set()\n"
    "        count = 0\n"
    "        for start in range(n):\n"
    "            if start in seen:\n"
    "                continue\n"
    "            count += 1\n"
    "            seen.add(start)\n"
    "            stack = [start]\n"
    "            while stack:\n"
    "                u = stack.pop()\n"
    "                for v in adj[u]:\n"
    "                    if v not in seen:\n"
    "                        seen.add(v)\n"
    "                        stack.append(v)\n"
    "        return count\n"
    "\n"
    "    base = components(None)\n"
    "    return [v for v in range(n) if components(v) > base]\n"
)


def reference(adj):
    """Component counts by union-find, independent of the oracle (Rule 27)."""
    n = len(adj)

    def components(skip):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        for u in range(n):
            if u == skip:
                continue
            for v in adj[u]:
                if v != skip:
                    parent[find(u)] = find(v)
        roots = {find(v) for v in range(n) if v != skip}
        return len(roots)

    base = components(None)
    return [v for v in range(n) if components(v) > base]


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
    ([[]], []),  # an isolated vertex is not a cut vertex
    ([[0]], []),  # a self-loop neither
    ([[1], [0]], []),  # one edge: removing an end leaves one node
    ([[1], [0, 2], [1]], [1]),  # a path of three
    ([[1, 2, 3], [0], [0], [0]], [0]),  # a star
    ([[1, 2], [0, 2], [0, 1]], []),  # a triangle
    ([[1], [0, 2, 3], [1], [1]], [1]),  # two leaves and a pendant on the middle
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("articulation_tarjan")(adj) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "adj",
    [
        [],
        [[]],
        [[1], []],
        [[1, 2], [0], [0]],
        [[2], [2], [0, 1]],
        [[1, 2], [0, 2], [0, 1, 3], [2]],
    ],
)
def test_edge_cases_match_oracle(adj):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((adj,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # degree above one: a triangle's nodes all have degree 2 but none is a cut
    assert lib("articulation_degree_decoy")([[1, 2], [0, 2], [0, 1]]) == [0, 1, 2]
    assert acl.SPECS[SPEC].oracle([[1, 2], [0, 2], [0, 1]]) == []
    # no back-edge update: a cycle's every node looks like a cut
    assert lib("articulation_noback_decoy")([[1, 2], [0, 2], [0, 1]]) == [1]
    assert acl.SPECS[SPEC].oracle([[1, 2], [0, 2], [0, 1]]) == []


# -- growth: the component recount is quadratic, the low-link pass is not --
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("articulation_rescan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("articulation_tarjan"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the low-link pass --
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library articulation_tarjan"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["cut_vertices"]([[1], [0, 2], [1]]) == [1]
