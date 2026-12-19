"""Tests for triangle_max_path: a bottom-up row fold instead of the recursion."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl

SPEC = "triangle_max_path"
SURFACE = (
    "def best_path(rows):\n"
    "    if not rows:\n"
    "        return 0\n"
    "    def walk(i, j):\n"
    "        if i == len(rows) - 1:\n"
    "            return rows[i][j]\n"
    "        return rows[i][j] + max(walk(i + 1, j), walk(i + 1, j + 1))\n"
    "    return walk(0, 0)\n"
)


def reference(rows):
    """Every top-down path as a bitmask of right steps (Rule 27)."""
    if not rows:
        return 0
    best = None
    for mask in range(1 << (len(rows) - 1)):
        j, total = 0, rows[0][0]
        for i in range(1, len(rows)):
            j += (mask >> (i - 1)) & 1
            total += rows[i][j]
        best = total if best is None or total > best else best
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


def triangle(n_rows, rng):
    return [[rng.randint(-9, 9) for _ in range(i + 1)] for i in range(n_rows)]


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
    ([[5]], 5),
    ([[1], [2, 3]], 4),
    ([[3], [7, 4], [2, 4, 6], [8, 5, 9, 3]], 23),  # Euler 18's example: 3 + 7 + 4 + 9
    ([[-1], [-2, -3]], -3),
]


@pytest.mark.parametrize("rows, want", HAND)
def test_values_by_hand(rows, want):
    assert acl.SPECS[SPEC].oracle(rows) == want
    assert reference(rows) == want
    for name in impls(False):
        assert lib(name)(rows) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "rows",
    [
        [],
        [[0]],
        [[True], [False, True]],
        [[0], [0, 0], [0, 0, 0]],  # all equal
        [[-5], [-1, -9], [-9, -9, -1]],
        [[0.5], [0.25, 0.125]],
    ],
)
def test_edge_cases_match_oracle(rows):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((rows,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (rows,)) == ("ok", expected), name


def test_input_is_not_mutated():
    rows = [[1], [2, 3], [4, 5, 6]]
    for name in impls(False):
        lib(name)(rows)
        assert rows == [[1], [2, 3], [4, 5, 6]], name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # greedy: the larger child each step; 0 -> 1 -> 0 misses 0 -> 0 -> 5
    rows = [[0], [0, 1], [5, 0, 0]]
    assert reference(rows) == 5
    assert lib("tri_greedy_decoy")(rows) == 1
    # each row's maximum, adjacency ignored: 0 + 1 + 5
    assert lib("tri_rowmax_decoy")(rows) == 6


# -- adversarial: every small triangle, a tall random one ------------------
def test_adversarial_every_small_triangle():
    for n_rows in range(4):
        cells = n_rows * (n_rows + 1) // 2
        for flat in itertools.product((-1, 0, 2), repeat=cells):
            rows = [list(flat[i * (i + 1) // 2 : (i + 1) * (i + 2) // 2]) for i in range(n_rows)]
            assert lib("tri_rows")(rows) == reference(rows), rows


def test_adversarial_tall_triangle():
    rows = triangle(14, random.Random(5))
    assert lib("tri_rows")(rows) == reference(rows)


# -- growth: the recursion doubles per row, the fold reads every cell once --
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("tri_recursive"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("tri_rows"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the fold -----------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library tri_rows"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["best_path"]([[3], [7, 4], [2, 4, 6], [8, 5, 9, 3]]) == 23
