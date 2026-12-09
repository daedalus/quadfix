"""Tests for search_sorted_matrix: locate target in a sorted matrix."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "search_sorted_matrix"
SOURCE_SCAN = (
    "def find(mat, t):\n"
    "    for r in range(len(mat)):\n"
    "        for c in range(len(mat[r])):\n"
    "            if mat[r][c] == t:\n"
    "                return (r, c)\n"
    "    return (-1, -1)\n"
)
SOURCE_STAIRCASE = (
    "def find(mat, t):\n"
    "    if not mat or not mat[0]:\n"
    "        return (-1, -1)\n"
    "    r = 0\n"
    "    c = len(mat[0]) - 1\n"
    "    while r < len(mat) and c >= 0:\n"
    "        if mat[r][c] == t:\n"
    "            return (r, c)\n"
    "        if mat[r][c] < t:\n"
    "            r += 1\n"
    "        else:\n"
    "            c -= 1\n"
    "    return (-1, -1)\n"
)
SOURCE_ROWS = (
    "def find(mat, t):\n"
    "    from bisect import bisect_left\n"
    "    for r in range(len(mat)):\n"
    "        j = bisect_left(mat[r], t)\n"
    "        if j < len(mat[r]) and mat[r][j] == t:\n"
    "            return (r, j)\n"
    "    return (-1, -1)\n"
)
SURFACE = {"scan": SOURCE_SCAN, "staircase": SOURCE_STAIRCASE, "rows": SOURCE_ROWS}
MAT = [[1, 3], [2, 4]]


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
    "mat, t, expected",
    [
        (MAT, 1, (0, 0)),
        (MAT, 3, (0, 1)),
        (MAT, 2, (1, 0)),
        (MAT, 4, (1, 1)),
        (MAT, 5, (-1, -1)),
        ([[7]], 7, (0, 0)),
        ([[1, 2, 3]], 2, (0, 1)),
        ([[1], [2], [3]], 3, (2, 0)),
    ],
)
def test_oracle_values_by_hand(mat, t, expected):
    assert acl.oracle_search_sorted_matrix(mat, t) == expected


@pytest.mark.parametrize(
    "mat, t, expected",
    [
        ([], 1, (-1, -1)),
        ([[]], 1, (-1, -1)),
        ([[9]], 9, (0, 0)),
        ([[9]], 1, (-1, -1)),
        (MAT, 0, (-1, -1)),
    ],
)
def test_edge_cases(mat, t, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (mat, t)) == ("ok", expected), (name, mat, t)


def test_decoy_fails_on_its_counterexample():
    # flattened [1, 3, 2, 4] is not sorted: bisect misses 2
    assert lib("search_sorted_matrix_flat_decoy")(MAT, 2) == (-1, -1)
    assert acl.oracle_search_sorted_matrix(MAT, 2) == (1, 0)


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "find")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_the_staircase(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library search_sorted_matrix_staircase"
    namespace = namespace_of(out.read_text())
    assert namespace["find"](MAT, 2) == (1, 0)
    assert namespace["find"](MAT, 9) == (-1, -1)
    assert namespace["find"]([], 1) == (-1, -1)


def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("search_sorted_matrix_scan"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("search_sorted_matrix_staircase"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
