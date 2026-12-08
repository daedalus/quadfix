"""Tests for the falling_path_sum problem: the cheapest way down a grid, one cell per row.

Row i + 1 may use the same column as row i or one of its neighbours. The oracle enumerates
every such path and adds the cells right to left, like the recursive reference.
"""

from __future__ import annotations

import argparse
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "falling_path_sum"

# The slow surface form: a slice minimum over the three columns above each cell, O(cols^2) per row.
SOURCE_SLOW = (
    "def min_path(c):\n"
    "    n = len(c[0])\n"
    "    best = c[0][:]\n"
    "    for i in range(1, len(c)):\n"
    "        cur = []\n"
    "        for j in range(n):\n"
    "            lo = max(0, j - 1)\n"
    "            hi = min(n, j + 2)\n"
    "            cur.append(c[i][j] + min(best[lo:hi]))\n"
    "        best = cur\n"
    "    return min(best)\n"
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
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def copy(c):
    return [row[:] for row in c]


def by_rows(c):
    """A second, independent linear DP used for grids too wide for the oracle."""
    best = list(c[0])
    for row in c[1:]:
        best = [row[j] + min(best[max(0, j - 1) : j + 2]) for j in range(len(row))]
    return min(best)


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
    assert acl.oracle_falling_path_sum([[1]]) == 1
    assert acl.oracle_falling_path_sum([[1, 2, 3]]) == 1  # one row: the cheapest cell
    assert acl.oracle_falling_path_sum([[1], [2], [3]]) == 6  # one column: every cell
    assert acl.oracle_falling_path_sum([[1, 2, 3], [4, 5, 6]]) == 5  # 1 then 4
    # row 1 may not jump two columns: -4 goes to -3, the -5 is out of reach from column 1
    assert acl.oracle_falling_path_sum([[-4, -3], [-3, -5]]) == -9


def test_by_rows_reference_agrees_with_the_oracle():
    rng = random.Random(11)
    for _ in range(50):
        rows, cols = rng.randint(1, 4), rng.randint(1, 4)
        c = [[rng.randint(-5, 5) for _ in range(cols)] for _ in range(rows)]
        assert by_rows(c) == acl.oracle_falling_path_sum(c)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "c",
    [
        [[7]],
        [[-3]],
        [[0, 0]],
        [[3, 3, 3], [3, 3, 3]],
        [[1, 2, 3, 4, 5]],
        [[1], [2], [3], [4], [5]],
        [[True, False], [False, True]],
        [[2**70, -(2**70)], [-(2**70), 2**70]],
        [[1.5, 2.5], [0.25, -0.5]],
    ],
)
def test_edge_cases_match_oracle(c):
    expected = acl.oracle_falling_path_sum(c)
    assert acl.SPECS[SPEC].oracle(c) == expected  # control
    for name in impls(False):
        assert acl.run_safe(lib(name), (copy(c),)) == ("ok", expected), (name, c)


def test_replacements_do_not_mutate_the_input():
    c = [[1, 8, 6, 2, 5], [4, 3, 7, 0, 9], [2, 2, 2, 2, 2]]
    for name in impls(False):
        args = copy(c)
        lib(name)(args)
        assert args == c, name


# -- falsification: the decoy is kept for a minimal counterexample ----------
def test_deque_decoy_fails_on_its_counterexample():
    c = [[-1, 0], [0, -1]]
    assert acl.run_safe(lib("falling_deque_decoy"), (copy(c),)) != (
        "ok",
        acl.oracle_falling_path_sum(c),
    )
    # the user's grid: -4 -> -5 gives -9, the decoy sees only -3 and returns -8
    assert lib("falling_deque_decoy")([[-4, -3], [-3, -5]]) == -8


# -- adversarial: shapes where the three-column window decides ---------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        [[(-1) ** (r + c) for c in range(n)] for r in range(n)],  # checkerboard: big drops
        [[c - r for c in range(n)] for r in range(n)],  # a descending hill per row
        [[r - c for c in range(n)] for r in range(n)],
        [[9] * n for _ in range(n)],
        [[0] * n for _ in range(n)],
        [[9 if k in (0, n - 1) else 0 for k in range(n)] for _ in range(n)],  # walls at the edges
        [[-c for c in range(n)] for _ in range(n)],
    ]
    for c in cases:
        expected = by_rows(c)
        if n <= 3:
            # the independent reference is checked against the definition where it is affordable
            assert expected == acl.oracle_falling_path_sum(c)
        for name in impls(False):
            assert acl.run_safe(lib(name), (copy(c),)) == ("ok", expected), (name, n)


# -- wide grids: all linear forms agree with the independent reference -------
@pytest.mark.parametrize("rows, cols", [(1, 400), (400, 1), (30, 50), (60, 61)])
def test_wide_grids_match_the_reference(rows, cols):
    rng = random.Random(rows * 1000 + cols)
    c = [[rng.choice((-9, -2, 0, 1, 3, 8, 0.5)) for _ in range(cols)] for _ in range(rows)]
    expected = by_rows(c)
    for name in impls(False):
        assert acl.run_safe(lib(name), (copy(c),)) == ("ok", expected), name


# -- wiring: --run identifies it and rewrites the quadratic form -------------
def test_run_identifies_and_does_not_rewrite_when_only_constant_factor_gains(tmp_path):
    # min over a 3-cell slice is O(1) in C, so measured growth is ~n for both forms;
    # the replacement is identified and named but never applied (never slower, no net win).
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SLOW, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library falling_")
    assert dyn.get("rewrite_skipped") == "replacement is not measurably faster"
    assert not out.exists()


def test_recursive_memo_completes_a_large_grid():
    # without the memo this would be 3 ** 399 calls
    rows, cols = 400, 3
    rng = random.Random(3)
    c = [[rng.randint(-9, 9) for _ in range(cols)] for _ in range(rows)]
    t0 = time.perf_counter()
    got = lib("falling_recursive")(copy(c))
    assert got == by_rows(c)
    assert time.perf_counter() - t0 < 5.0
