"""Tests for minimum_cost_path: cheapest right/down path, top-left to bottom-right."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "minimum_cost_path"
SOURCE_ENUM = (
    "def cheapest(m):\n"
    "    rows, cols = len(m), len(m[0])\n"
    "    best = [None]\n"
    "    def rec(i, j, cost):\n"
    "        cost += m[i][j]\n"
    "        if i == rows - 1 and j == cols - 1:\n"
    "            if best[0] is None or cost < best[0]:\n"
    "                best[0] = cost\n"
    "            return\n"
    "        if i + 1 < rows:\n"
    "            rec(i + 1, j, cost)\n"
    "        if j + 1 < cols:\n"
    "            rec(i, j + 1, cost)\n"
    "    rec(0, 0, 0)\n"
    "    return best[0]\n"
)
SOURCE_DP = (
    "def cheapest(m):\n"
    "    a = [row[:] for row in m]\n"
    "    for j in range(1, len(a[0])):\n"
    "        a[0][j] += a[0][j - 1]\n"
    "    for i in range(1, len(a)):\n"
    "        a[i][0] += a[i - 1][0]\n"
    "    for i in range(1, len(a)):\n"
    "        for j in range(1, len(a[0])):\n"
    "            a[i][j] += min(a[i - 1][j], a[i][j - 1])\n"
    "    return a[-1][-1]\n"
)
SURFACE = {"enum": SOURCE_ENUM, "dp": SOURCE_DP}
GREEDY_TRAP = [[1, 1, 1], [2, 2, 3], [1, 1, 1]]


def lib(name):
    src = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == name)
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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize(
    "matrix, expected",
    [
        ([[2, 1], [3, 1], [4, 2]], 6),
        ([[2, 1, 4], [2, 1, 3], [3, 2, 1]], 7),
        (GREEDY_TRAP, 6),
        ([[5]], 5),
        ([[1, 2, 3]], 6),  # single row: only one path
        ([[1], [2], [3]], 6),  # single column
        ([[1, 100], [100, 1]], 102),
        ([[-1, 2], [3, -4]], -3),  # negatives allowed (moves only right/down)
    ],
)
def test_oracle_values_by_hand(matrix, expected):
    assert acl.oracle_minimum_cost_path(matrix) == expected


@pytest.mark.parametrize(
    "matrix, expected",
    [
        ([[0]], 0),
        ([[1, 1], [1, 1]], 3),
        ([[10, 1, 1], [1, 1, 1], [1, 1, 1]], 14),
    ],
)
def test_edge_cases(matrix, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (matrix,)) == ("ok", expected), (name, matrix)


def test_library_impls_do_not_mutate_the_input():
    matrix = [[4, 1, 2], [3, 5, 1], [2, 1, 3]]
    snapshot = [row[:] for row in matrix]
    for name in impls(False):
        lib(name)(matrix)
        assert matrix == snapshot, name


def test_decoy_fails_on_its_counterexample():
    # step-greedy walks the top row into the 3 (cost 7); the optimum is 6
    assert lib("minimum_cost_path_greedy_decoy")(GREEDY_TRAP) == 7
    assert acl.oracle_minimum_cost_path(GREEDY_TRAP) == 6


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "cheapest")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_enumeration_to_the_dp_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_ENUM, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library minimum_cost_path_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["cheapest"]([[2, 1, 4], [2, 1, 3], [3, 2, 1]]) == 7
    assert namespace["cheapest"](GREEDY_TRAP) == 6


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) is an n x 2 matrix: the enumeration walks every prefix of every
    # path (quadratic), the DP touches each cell once (linear)
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("minimum_cost_path_enum"), spec, [50, 100, 200])
    fast = measure_growth(lib("minimum_cost_path_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
