"""Tests for the transitive_closure problem: reach[i][j] iff a path of >= 1 edges."""

from __future__ import annotations

import argparse
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "transitive_closure"
SOURCE_LOOP = (
    "def transitive_closure(graph):\n"
    "    n = len(graph)\n"
    "    reach = [row[:] for row in graph]\n"
    "\n"
    "    for k in range(n):\n"
    "        for i in range(n):\n"
    "            for j in range(n):\n"
    "                reach[i][j] |= reach[i][k] & reach[k][j]\n"
    "\n"
    "    return reach\n"
)
SOURCE_OR = (
    "def closure(graph):\n"
    "    n = len(graph)\n"
    "    reach = [row[:] for row in graph]\n"
    "\n"
    "    for k in range(n):\n"
    "        for i in range(n):\n"
    "            for j in range(n):\n"
    "                reach[i][j] = reach[i][j] or (reach[i][k] and reach[k][j])\n"
    "\n"
    "    return reach\n"
)
SURFACE = {"loop": SOURCE_LOOP, "or": SOURCE_OR}
BIG = 24  # above the bitset cutoff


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
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def graph_of(n, edges):
    g = [[0] * n for _ in range(n)]
    for i, j in edges:
        g[i][j] = 1
    return g


def chain(n):
    return graph_of(n, [(i, i + 1) for i in range(n - 1)])


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) ---------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_transitive_closure([]) == []
    assert acl.oracle_transitive_closure([[0]]) == [[0]]  # no self loop, no path
    assert acl.oracle_transitive_closure([[1]]) == [[1]]
    assert acl.oracle_transitive_closure(chain(3)) == [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    cycle = graph_of(3, [(0, 1), (1, 2), (2, 0)])
    assert acl.oracle_transitive_closure(cycle) == [[1, 1, 1]] * 3


# -- edge cases (Rule 29): empty, one node, self loops, no edges, a full graph ---
@pytest.mark.parametrize("n", [0, 1, 2, 7, 8, 9, BIG])
def test_edge_cases_match_the_oracle(n):
    rng = random.Random(n)
    cases = [
        [[0] * n for _ in range(n)],
        [[1] * n for _ in range(n)],
        chain(n),
        [[1 if rng.random() < 0.15 else 0 for _ in range(n)] for _ in range(n)],
    ]
    for g in cases:
        for name in impls(False):
            assert acl.run_safe(lib(name), (g,)) == ("ok", acl.oracle_transitive_closure(g)), name


def test_closure_is_transitive_and_contains_the_graph():
    # independent of the oracle: g <= closure, and (i -> k, k -> j) implies i -> j
    rng = random.Random(3)
    g = [[1 if rng.random() < 0.08 else 0 for _ in range(BIG)] for _ in range(BIG)]
    for name in impls(False):
        c = lib(name)([row[:] for row in g])
        assert all(c[i][j] >= g[i][j] for i in range(BIG) for j in range(BIG)), name
        assert not any(
            c[i][k] and c[k][j] and not c[i][j]
            for i in range(BIG)
            for j in range(BIG)
            for k in range(BIG)
        ), name


def test_input_matrix_is_not_modified():
    g = chain(BIG)
    before = [row[:] for row in g]
    for name in impls(False):
        lib(name)(g)
        assert g == before, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    cycle = graph_of(3, [(0, 1), (1, 2), (2, 0)])
    # intermediate node as the middle loop: the 3-cycle is left incomplete
    assert lib("closure_swapped_order_decoy")(cycle) != acl.oracle_transitive_closure(cycle)
    # reflexive closure: a lone node without a self loop reaches itself
    assert lib("closure_reflexive_decoy")([[0]]) != acl.oracle_transitive_closure([[0]])


# -- adversarial: ragged and non-matrix input keeps the loop's behaviour -------
@pytest.mark.parametrize(
    "g",
    [
        [[0, 1, 0], [1, 0]],  # short row
        [[0, 1], [1, 0], [0, 0]],  # taller than wide
        [1, 2, 3],  # not rows
    ],
)
def test_ragged_input_matches_the_reference_form(g):
    slow = acl.run_safe(lib("closure_loop"), (g,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (g,)) == slow, name


def test_big_ragged_matrix_keeps_the_loop_behaviour():
    g = chain(BIG)
    g[5] = g[5][:-1]  # one short row above the cutoff
    slow = acl.run_safe(lib("closure_loop"), (g,))
    assert slow[0] == "raise"
    assert acl.run_safe(lib("closure_bitset"), (g,)) == slow


def test_bool_entries_compare_equal():
    g = [[bool(v) for v in row] for row in chain(BIG)]

    # the independent control: plain Floyd-Warshall over booleans
    def reach(m):
        r = [row[:] for row in m]
        for k in range(len(r)):
            for i in range(len(r)):
                for j in range(len(r)):
                    r[i][j] = r[i][j] or (r[i][k] and r[k][j])
        return r

    control = reach(g)
    assert lib("closure_loop")([row[:] for row in g]) == control  # the reference passes
    assert lib("closure_bitset")(g) == control


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_loop_to_the_bitset(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_LOOP, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library closure_bitset"
    namespace = {}
    exec(compile(out.read_text(), "t.py", "exec"), namespace)  # noqa: S102
    g = chain(BIG)
    assert namespace["transitive_closure"](g) == acl.oracle_transitive_closure(g)


# -- never slower (Rule 33): interleaved min-of-N -----------------------------------
def best_of_pair(slow, fast, g, repeat):
    best_slow = best_fast = float("inf")
    for _ in range(repeat):
        a, b = [row[:] for row in g], [row[:] for row in g]
        t0 = time.perf_counter()
        slow(a)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        fast(b)
        best_fast = min(best_fast, time.perf_counter() - t0)
    return best_slow, best_fast


@pytest.mark.parametrize("n", [1, 3, 7, 8, 12, 32])
def test_bitset_is_not_slower(n):
    rng = random.Random(n)
    g = [[1 if rng.random() < 0.3 else 0 for _ in range(n)] for _ in range(n)]
    best_slow, best_fast = best_of_pair(lib("closure_loop"), lib("closure_bitset"), g, 60)
    assert best_fast < best_slow * 1.25  # a gap inside timer noise


def test_bitset_is_faster_on_a_large_graph():
    rng = random.Random(9)
    g = [[1 if rng.random() < 0.1 else 0 for _ in range(64)] for _ in range(64)]
    best_slow, best_fast = best_of_pair(lib("closure_loop"), lib("closure_bitset"), g, 3)
    assert best_fast < best_slow
