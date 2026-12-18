"""Tests for maximal_rectangle: a histogram stack per row instead of every rectangle."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "maximal_rectangle"
SURFACE = (
    "def biggest(g):\n"
    "    best = 0\n"
    "    rows = len(g)\n"
    "    cols = len(g[0]) if rows else 0\n"
    "    for top in range(rows):\n"
    "        for left in range(cols):\n"
    "            for bottom in range(top, rows):\n"
    "                for right in range(left, cols):\n"
    "                    ok = True\n"
    "                    for i in range(top, bottom + 1):\n"
    "                        for j in range(left, right + 1):\n"
    "                            if g[i][j] != 1:\n"
    "                                ok = False\n"
    "                    if ok:\n"
    "                        best = max(best, (bottom - top + 1) * (right - left + 1))\n"
    "    return best\n"
)


def reference(grid):
    """Grow a width per (top, left) row by row (Rule 27)."""
    rows = len(grid)
    cols = len(grid[0]) if rows else 0
    best = 0
    for top in range(rows):
        for left in range(cols):
            width = cols - left
            for bottom in range(top, rows):
                run = 0
                while run < width and grid[bottom][left + run] == 1:
                    run += 1
                width = run
                best = max(best, width * (bottom - top + 1))
    return best


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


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


HAND = [
    ([], 0),
    ([[]], 0),
    ([[0]], 0),
    ([[1]], 1),
    ([[1, 1], [1, 0]], 2),
    ([[1, 1, 1], [1, 1, 1]], 6),
    ([[1, 0, 1, 0, 0], [1, 0, 1, 1, 1], [1, 1, 1, 1, 1], [1, 0, 0, 1, 0]], 6),
    ([[True, 2], [1, 1]], 2),  # True == 1, 2 is not a one
]


@pytest.mark.parametrize("grid, want", HAND)
def test_values_by_hand(grid, want):
    assert acl.SPECS[SPEC].oracle(grid) == want
    assert reference(grid) == want
    assert lib("rect_histogram")(grid) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # a zero cell does not reset its column's height
    assert lib("rect_noreset_decoy")([[0, 1], [1, 0]]) == 2
    assert reference([[0, 1], [1, 0]]) == 1


# -- adversarial: strings and floats as cells, larger random grids -----------
def test_adversarial_inputs():
    rng = random.Random(11)
    grids = [
        [["1", 1], [1, 1.0]],
        [[1] * 40 for _ in range(3)],
        [[rng.random() < 0.8 for _ in range(12)] for _ in range(12)],
    ]
    for grid in grids:
        assert lib("rect_histogram")(grid) == reference(grid)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library rect_histogram"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["biggest"]([[1, 1], [1, 0]]) == 2
