"""Tests for max_flow: Dinic's phases instead of one unit per augmenting path."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl

SPEC = "max_flow"
SURFACE = (
    "def flow(adj, s, t):\n"
    "    cap = {}\n"
    "    for u in range(len(adj)):\n"
    "        for v, c in adj[u]:\n"
    "            row = cap.setdefault(u, {})\n"
    "            row[v] = row.get(v, 0) + c\n"
    "    total = 0\n"
    "    while True:\n"
    "        parent = {s: s}\n"
    "        stack = [s]\n"
    "        while stack and t not in parent:\n"
    "            u = stack.pop()\n"
    "            for v, c in cap.get(u, {}).items():\n"
    "                if c > 0 and v not in parent:\n"
    "                    parent[v] = u\n"
    "                    stack.append(v)\n"
    "        if t not in parent:\n"
    "            return total\n"
    "        v = t\n"
    "        while v != s:\n"
    "            u = parent[v]\n"
    "            cap[u][v] -= 1\n"
    "            row = cap.setdefault(v, {})\n"
    "            row[u] = row.get(u, 0) + 1\n"
    "            v = u\n"
    "        total += 1\n"
)


def reference(adj, s, t):
    """Minimum cut by enumeration, independent of the oracle (Rule 27)."""
    n = len(adj)
    cap = [[0] * n for _ in range(n)]
    for u in range(n):
        for v, c in adj[u]:
            cap[u][v] += c
    best = None
    for size in range(1, n):
        for side in itertools.combinations([v for v in range(n) if v not in (s, t)], size - 1):
            cut = {s, *side}
            total = sum(cap[u][v] for u in cut for v in range(n) if v not in cut)
            if best is None or total < best:
                best = total
    return best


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
    ([[], []], 0, 1, 0),
    ([[[1, 5]], []], 0, 1, 5),  # one edge of capacity 5
    ([[[1, 1], [2, 1]], [[2, 1]], []], 0, 2, 2),  # both routes to 2
    ([[[1, 2], [2, 2]], [[2, 1], [3, 2]], [[3, 3]], []], 0, 3, 4),
    ([[[1, 2]], [[0, 2]]], 0, 1, 2),  # the reverse edge never adds flow
]


@pytest.mark.parametrize("adj, s, t, want", HAND)
def test_values_by_hand(adj, s, t, want):
    assert acl.SPECS[SPEC].oracle(adj, s, t) == want
    assert reference(adj, s, t) == want
    assert lib("flow_dinic")(adj, s, t) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([[[1, 5], [1, 2]], []], 0, 1),  # parallel edges sum
        ([[[1, 0]], [[0, 0]]], 0, 1),  # zero capacities
        ([[[1, 3]], [[2, 3]], []], 0, 2),
        ([[[1, 1], [2, 1]], [[2, 1], [3, 1]], [[3, 1]], []], 0, 3),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # capacity forgotten: one use per edge, 5 becomes 1
    assert lib("flow_paths_decoy")([[[1, 5]], []], 0, 1) == 1
    assert acl.SPECS[SPEC].oracle([[[1, 5]], []], 0, 1) == 5
    # parallel edges overwritten: the last capacity wins
    assert lib("flow_overwrite_decoy")([[[1, 1], [1, 2]], []], 0, 1) == 2
    assert acl.SPECS[SPEC].oracle([[[1, 1], [1, 2]], []], 0, 1) == 3


# -- growth: unit augmentations are quadratic, Dinic's phases are not ------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("flow_dfs_unit"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("flow_dinic"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks Dinic -----------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library flow_dinic"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["flow"]([[[1, 5]], []], 0, 1) == 5
