"""Tests for max_bipartite_matching: augmenting paths instead of every matching."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl

SPEC = "max_bipartite_matching"
SURFACE = (
    "def match(adj):\n"
    "    best = [0]\n"
    "\n"
    "    def go(i, used, count):\n"
    "        if count + (len(adj) - i) <= best[0]:\n"
    "            return\n"
    "        if i == len(adj):\n"
    "            best[0] = count\n"
    "            return\n"
    "        go(i + 1, used, count)\n"
    "        for r in adj[i]:\n"
    "            if r not in used:\n"
    "                used.add(r)\n"
    "                go(i + 1, used, count + 1)\n"
    "                used.remove(r)\n"
    "\n"
    "    go(0, set(), 0)\n"
    "    return best[0]\n"
)


def reference(adj):
    """Largest k rows assignable distinct rights, by every k-subset and every
    injective assignment, independent of the oracle (Rule 27)."""
    n = len(adj)
    for k in range(n, 0, -1):
        for rows in itertools.combinations(range(n), k):
            rights = sorted({r for i in rows for r in adj[i]})
            for pick in itertools.permutations(rights, k):
                if all(pick[t] in adj[rows[t]] for t in range(k)):
                    return k
    return 0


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
    ([], 0),
    ([[], []], 0),  # no edges
    ([[0]], 1),
    ([[0], [0]], 1),  # one right node, two left
    ([[0, 1], [0]], 2),  # the first left must give up 0
    ([[0], [0, 1]], 2),
    ([[0, 1], [0, 1]], 2),
    ([[0, 0]], 1),  # a repeated neighbour is one edge
]


@pytest.mark.parametrize("adj, want", HAND)
def test_values_by_hand(adj, want):
    assert acl.SPECS[SPEC].oracle(adj) == want
    assert reference(adj) == want
    assert lib("matching_kuhn")(adj) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "adj",
    [
        [],
        [[]],
        [[0, 1, 2]],
        [[0], [1], [2]],
        [[2, 1, 0], [0]],
        [[0, 0, 0], [0]],
        [[0, 1], [], [1]],
    ],
)
def test_edge_cases_match_oracle(adj):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((adj,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (adj,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # greedy takes right 0 for left 0 and strands left 1
    assert lib("matching_greedy_decoy")([[0, 1], [0]]) == 1
    assert acl.SPECS[SPEC].oracle([[0, 1], [0]]) == 2
    # counting left nodes ignores the collision on right 0
    assert lib("matching_leftcount_decoy")([[0], [0]]) == 2
    assert acl.SPECS[SPEC].oracle([[0], [0]]) == 1


# -- growth: the exhaustive search explodes, augmenting paths do not --------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("matching_search"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("matching_kuhn"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the augmenting impl
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library matching_kuhn"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["match"]([[0, 1], [0]]) == 2
