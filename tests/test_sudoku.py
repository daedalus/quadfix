"""Tests for sudoku: complete a uniquely-solvable puzzle (0 = empty)."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "sudoku"
WIKI_PUZZLE = "530070000600195000098000060800060003400803001700020006060000280000419005000080079"
WIKI_SOLUTION = "534678912672195348198342567859761423426853791713924856961537284287419635345286179"
SOL4 = [[1, 2, 3, 4], [3, 4, 1, 2], [2, 3, 4, 1], [4, 1, 2, 3]]
UNSOLVABLE4 = [[0, 0, 3, 4], [0, 2, 0, 0], [1, 0, 0, 0], [2, 0, 0, 0]]
BOXDUP4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
EMPTY4_FIRST = [[1, 2, 3, 4], [3, 4, 1, 2], [2, 1, 4, 3], [4, 3, 2, 1]]
EMPTY4_NOBOX = [[1, 2, 3, 4], [2, 1, 4, 3], [3, 4, 1, 2], [4, 3, 2, 1]]

SOURCE_SCAN = (
    "def solve(grid):\n"
    "    g = [row[:] for row in grid]\n"
    "    s = len(g)\n"
    "    b = int(s ** 0.5)\n"
    "    def ok(r, c, v):\n"
    "        for i in range(s):\n"
    "            if g[r][i] == v or g[i][c] == v:\n"
    "                return False\n"
    "        for i in range(r // b * b, r // b * b + b):\n"
    "            for j in range(c // b * b, c // b * b + b):\n"
    "                if g[i][j] == v:\n"
    "                    return False\n"
    "        return True\n"
    "    for r in range(s):\n"
    "        for c in range(s):\n"
    "            if g[r][c]:\n"
    "                v = g[r][c]\n"
    "                g[r][c] = 0\n"
    "                good = 1 <= v <= s and ok(r, c, v)\n"
    "                g[r][c] = v\n"
    "                if not good:\n"
    "                    return None\n"
    "    def dfs():\n"
    "        for r in range(s):\n"
    "            for c in range(s):\n"
    "                if g[r][c] == 0:\n"
    "                    for v in range(1, s + 1):\n"
    "                        if ok(r, c, v):\n"
    "                            g[r][c] = v\n"
    "                            if dfs():\n"
    "                                return True\n"
    "                            g[r][c] = 0\n"
    "                    return False\n"
    "        return True\n"
    "    return g if dfs() else None\n"
)
SOURCE_MRV = (
    "def solve(grid):\n"
    "    g = [row[:] for row in grid]\n"
    "    s = len(g)\n"
    "    b = int(s ** 0.5)\n"
    "    def cand(r, c):\n"
    "        used = set(g[r])\n"
    "        used.update(g[i][c] for i in range(s))\n"
    "        for i in range(r // b * b, r // b * b + b):\n"
    "            used.update(g[i][c // b * b : c // b * b + b])\n"
    "        return [v for v in range(1, s + 1) if v not in used]\n"
    "    for r in range(s):\n"
    "        for c in range(s):\n"
    "            if g[r][c]:\n"
    "                v = g[r][c]\n"
    "                if not 1 <= v <= s:\n"
    "                    return None\n"
    "                g[r][c] = 0\n"
    "                good = v in cand(r, c)\n"
    "                g[r][c] = v\n"
    "                if not good:\n"
    "                    return None\n"
    "    def dfs():\n"
    "        best = None\n"
    "        best_cand = None\n"
    "        for r in range(s):\n"
    "            for c in range(s):\n"
    "                if g[r][c] == 0:\n"
    "                    cs = cand(r, c)\n"
    "                    if best_cand is None or len(cs) < len(best_cand):\n"
    "                        best = (r, c)\n"
    "                        best_cand = cs\n"
    "        if best is None:\n"
    "            return True\n"
    "        r, c = best\n"
    "        for v in best_cand:\n"
    "            g[r][c] = v\n"
    "            if dfs():\n"
    "                return True\n"
    "            g[r][c] = 0\n"
    "        return False\n"
    "    return g if dfs() else None\n"
)
SOURCE_BITMASK = (
    "def solve(grid):\n"
    "    s = len(grid)\n"
    "    b = int(s ** 0.5)\n"
    "    g = [row[:] for row in grid]\n"
    "    rows = [0] * s\n"
    "    cols = [0] * s\n"
    "    boxes = [0] * s\n"
    "    for r in range(s):\n"
    "        for c in range(s):\n"
    "            v = g[r][c]\n"
    "            if v:\n"
    "                if not 1 <= v <= s:\n"
    "                    return None\n"
    "                bit = 1 << (v - 1)\n"
    "                bi = (r // b) * b + c // b\n"
    "                if rows[r] & bit or cols[c] & bit or boxes[bi] & bit:\n"
    "                    return None\n"
    "                rows[r] |= bit\n"
    "                cols[c] |= bit\n"
    "                boxes[bi] |= bit\n"
    "    full = (1 << s) - 1\n"
    "    def dfs():\n"
    "        for r in range(s):\n"
    "            for c in range(s):\n"
    "                if g[r][c] == 0:\n"
    "                    bi = (r // b) * b + c // b\n"
    "                    m = full & ~(rows[r] | cols[c] | boxes[bi])\n"
    "                    while m:\n"
    "                        bit = m & -m\n"
    "                        m ^= bit\n"
    "                        g[r][c] = bit.bit_length()\n"
    "                        rows[r] |= bit\n"
    "                        cols[c] |= bit\n"
    "                        boxes[bi] |= bit\n"
    "                        if dfs():\n"
    "                            return True\n"
    "                        g[r][c] = 0\n"
    "                        rows[r] ^= bit\n"
    "                        cols[c] ^= bit\n"
    "                        boxes[bi] ^= bit\n"
    "                    return False\n"
    "        return True\n"
    "    return g if dfs() else None\n"
)
SURFACE = {"scan": SOURCE_SCAN, "mrv": SOURCE_MRV, "bitmask": SOURCE_BITMASK}


def grid_of(text):
    return [[int(text[r * 9 + c]) for c in range(9)] for r in range(9)]


def is_valid_complete(g):
    s = len(g)
    b = int(s**0.5)
    want = set(range(1, s + 1))
    if any(set(row) != want for row in g):
        return False
    if any({g[r][c] for r in range(s)} != want for c in range(s)):
        return False
    for r0 in range(0, s, b):
        for c0 in range(0, s, b):
            if {g[r][c] for r in range(r0, r0 + b) for c in range(c0, c0 + b)} != want:
                return False
    return True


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
    "puzzle, expected",
    [
        (grid_of(WIKI_PUZZLE), grid_of(WIKI_SOLUTION)),
        ([row[:] for row in SOL4], SOL4),
    ],
)
def test_oracle_values_by_hand(puzzle, expected):
    assert acl.oracle_sudoku(puzzle) == expected


def test_oracle_empty_4x4_is_the_first_completion():
    assert acl.oracle_sudoku([[0] * 4 for _ in range(4)]) == EMPTY4_FIRST


@pytest.mark.parametrize(
    "puzzle, expected",
    [
        ([[0, 2, 3, 4], [3, 4, 1, 2], [2, 3, 4, 1], [4, 1, 2, 3]], SOL4),
        (BOXDUP4, None),  # two 1s in one box: givens conflict
        (UNSOLVABLE4, None),  # valid givens, but (0,0) has no candidate
        ([[1, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], None),
    ],
)
def test_edge_cases(puzzle, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (puzzle,)) == ("ok", expected), (name, puzzle)


def test_empty_4x4_every_solver_returns_a_valid_completion():
    # many completions exist: any valid one is correct, not only the first
    for name in impls(False):
        got = lib(name)([[0] * 4 for _ in range(4)])
        assert is_valid_complete(got), name


def test_bool_given_behaves_as_one():
    puzzle = [[True, 0, 3, 4], [3, 4, 1, 2], [2, 3, 4, 1], [4, 1, 2, 3]]
    for name in impls(False):
        assert acl.run_safe(lib(name), (puzzle,)) == ("ok", SOL4), name


def test_library_impls_do_not_mutate_the_input():
    puzzle = grid_of(WIKI_PUZZLE)
    snapshot = [row[:] for row in puzzle]
    for name in impls(False):
        lib(name)(puzzle)
        assert puzzle == snapshot, name


def test_decoy_fails_on_its_counterexample():
    # row/col-only search completes the empty 4x4 into a Latin square whose
    # boxes repeat digits: not a Sudoku completion
    assert lib("sudoku_nobox_decoy")([[0] * 4 for _ in range(4)]) == EMPTY4_NOBOX
    assert acl.oracle_sudoku([[0] * 4 for _ in range(4)]) == EMPTY4_FIRST


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "solve")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_the_bitmask_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library sudoku_bitmask"
    namespace = namespace_of(out.read_text())
    assert namespace["solve"](grid_of(WIKI_PUZZLE)) == grid_of(WIKI_SOLUTION)
    assert namespace["solve"](UNSOLVABLE4) is None


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) empties the first 81*n//200 cells of the canonical 9x9
    # solution: the scan solver's tries grow superlinearly, MRV stays
    # near-linear, so both the costs and the slopes separate
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("sudoku_naive"), spec, [40, 80, 120, 160])
    fast = measure_growth(lib("sudoku_bitmask"), spec, [40, 80, 120, 160])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
