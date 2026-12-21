"""Tests for is_bipartite: the colouring enumeration against the BFS pass."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "is_bipartite"
# the crown graph (K3,3 minus a matching), vertex order a0, b0, b1, b2, a1, a2
CROWN = [[2, 3], [4, 5], [0, 5], [0, 4], [1, 2], [1, 2, 3]]
SURFACE = (
    "def two_colours(adj):\n"
    "    n = len(adj)\n"
    "    for mask in range(1 << n):\n"
    "        ok = True\n"
    "        for u in range(n):\n"
    "            for v in adj[u]:\n"
    "                if (mask >> u & 1) == (mask >> v & 1):\n"
    "                    ok = False\n"
    "        if ok:\n"
    "            return True\n"
    "    return False\n"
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
    ([], True),  # no edge to conflict
    ([[0]], False),  # a self-loop cannot differ from itself
    ([[1], [0]], True),  # one edge
    ([[1, 2], [0, 2], [0, 1]], False),  # a triangle
    ([[1, 3], [0, 2], [1, 3], [0, 2]], True),  # a 4-cycle
    (CROWN, True),  # K3,3 minus a matching
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    for name in impls(False):
        assert lib(name)(adj) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("adj", [[[]], [[], []], [[1], [0], []]])
def test_edge_cases_match_the_enumeration(adj):
    expected = acl.run_safe(lib("bip_colourings"), (adj,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # first-fit colouring in vertex order: the crown needs a third colour
    assert lib("bip_greedy_decoy")(CROWN) is False
    assert acl.SPECS[SPEC].oracle(CROWN) is True
    # only the component of vertex 0: the triangle in the second component
    triangle_after = [[1], [0], [3, 4], [2, 4], [2, 3]]
    assert lib("bip_firstcomponent_decoy")(triangle_after) is True
    assert acl.SPECS[SPEC].oracle(triangle_after) is False


# -- adversarial: random symmetric graphs against the oracle ------------------
def test_adversarial_random_graphs():
    fast = lib("bip_bfs")
    rng = random.Random(4242)
    for _ in range(300):
        n = rng.randint(0, 9)
        adj = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u, n):
                if rng.random() < 0.35:
                    adj[u].append(v)
                    if v != u:
                        adj[v].append(u)
        assert fast(adj) == acl.SPECS[SPEC].oracle(adj), adj


# -- growth: 2^n colourings against one pass ---------------------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("bip_colourings"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("bip_bfs"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the BFS ------------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library bip_bfs"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["two_colours"]([[1], [0]]) is True
    assert ns["two_colours"]([[1, 2], [0, 2], [0, 1]]) is False
