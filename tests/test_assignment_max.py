"""Tests for assignment_max: the best total of one entry per row, distinct columns."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "assignment_max"
SURFACE = {
    # the p345b shape: every partial assignment of columns to rows extended
    # row by row - the permutation tree in plain Python
    "perms": (
        "def best_assignment(grid):\n    m = len(grid)\n    if m == 0:\n"
        "        return 0\n    k = len(grid[0])\n    best = None\n"
        "    partials = [([], 0)]\n    for i in range(m):\n        nxt = []\n"
        "        for cols, total in partials:\n            for c in range(k):\n"
        "                if c not in cols:\n"
        "                    nxt.append((cols + [c], total + grid[i][c]))\n"
        "        partials = nxt\n    for cols, total in partials:\n"
        "        if best is None or total > best:\n            best = total\n"
        "    return best\n"
    ),
    # the bitmask DP over the column subsets: already the fast shape
    "dp": (
        "def best_assignment(grid):\n    m = len(grid)\n    if m == 0:\n"
        "        return 0\n    k = len(grid[0])\n"
        "    best = [0] + [None] * ((1 << k) - 1)\n"
        "    for mask in range(1, 1 << k):\n"
        "        row = bin(mask).count('1') - 1\n"
        "        if row >= m:\n            continue\n        top = None\n"
        "        mm = mask\n        while mm:\n"
        "            low = mm & -mm\n            c = low.bit_length() - 1\n"
        "            prev = best[mask ^ low]\n            if prev is not None:\n"
        "                cand = prev + grid[row][c]\n"
        "                if top is None or cand > top:\n                    top = cand\n"
        "            mm ^= low\n        best[mask] = top\n    out = None\n"
        "    for mask in range(1 << k):\n"
        "        if bin(mask).count('1') == m and best[mask] is not None:\n"
        "            if out is None or best[mask] > out:\n                out = best[mask]\n"
        "    return out\n"
    ),
}


def reference(grid):
    # independent of the oracle and of the library (Rule 27): a recursive scan
    # over the rows, the used columns in a frozenset carried along
    m = len(grid)
    k = len(grid[0]) if m else 0

    def best_from(i, used):
        if i == m:
            return 0
        return max(grid[i][c] + best_from(i + 1, used | {c}) for c in range(k) if c not in used)

    return best_from(0, frozenset()) if m else 0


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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


def test_oracle_matches_the_independent_reference():
    spec = acl.SPECS[SPEC]
    for args in itertools.chain(spec._exhaustive(), spec._random(random.Random(7))):
        assert spec.oracle(*acl.copy_args(args)) == reference(*acl.copy_args(args)), args


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "best_assignment")
    assert fn["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "grid, expected",
    [
        ([], 0),  # the empty assignment
        ([[7]], 7),  # one row, one column
        ([[3, 2], [3, 1]], 5),  # 3 + 2: the greedy-by-row takes 3 + 1
        ([[1, 2, 3], [6, 5, 4], [7, 8, 9]], 17),  # 2 + 6 + 9 (or 3 + 6 + 8)
        ([[0, 0], [0, 0]], 0),  # every assignment ties
        ([[5, 5], [5, 5]], 10),
    ],
)
def test_oracle_values_by_hand(grid, expected):
    assert acl.SPECS[SPEC].oracle(grid) == expected


def test_oracle_rejects_tall_matrices():
    # more rows than columns: no assignment exists, the case sets keep them out
    with pytest.raises(ValueError):
        acl.SPECS[SPEC].oracle([[1, 2], [3, 4], [5, 6]])


# -- edge cases (Rule 29): empty, one row, ties, wide rectangles --------------
@pytest.mark.parametrize(
    "grid",
    [
        [],
        [[4]],
        [[1, 2, 3, 4]],
        [[3, 2], [3, 1]],
        [[0, 1, 2], [5, 4, 3]],
        [[9, 1, 1], [1, 9, 1], [1, 1, 9]],
        [[-1, -2], [-3, -4]],
    ],
)
def test_edge_cases_match_the_reference(grid):
    for name in impls(False):
        assert acl.run_safe(lib(name), (grid,)) == ("ok", reference(grid)), (name, grid)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_is_greedy_by_row():
    # row 0 takes its best column (3 at index 0), row 1 is left with 1:
    # 4, not the optimum 5 (3 + 2)
    assert lib("assignment_max_greedy_decoy")([[3, 2], [3, 1]]) == 4
    assert reference([[3, 2], [3, 1]]) == 5


# -- adversarial: random rectangles agree with the reference -------------------
@pytest.mark.parametrize("seed", range(5))
def test_random_matrices_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        m = rng.randint(1, 4)
        k = rng.randint(m, 6)
        grid = [[rng.randint(0, 9) for _ in range(k)] for _ in range(m)]
        assert lib("assignment_max_dp")(grid) == reference(grid), grid


def test_negative_values_match_the_reference():
    rng = random.Random(9)
    for _ in range(20):
        m = rng.randint(1, 3)
        k = rng.randint(m, 4)
        grid = [[rng.randint(-9, 9) for _ in range(k)] for _ in range(m)]
        assert lib("assignment_max_dp")(grid) == reference(grid), grid


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_perms_form(tmp_path):
    # the permutation tree is visible to the line counter, so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["perms"], opts(rewrite=str(out)))
    fn = next(f for f in report["functions"] if f["name"] == "best_assignment")
    dyn = fn["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library assignment_max_dp"
    namespace = namespace_of(out.read_text())
    for grid in ([[3, 2], [3, 1]], [], [[7]], [[1, 2, 3], [6, 5, 4], [7, 8, 9]]):
        assert namespace["best_assignment"](grid) == reference(grid), grid


def test_dp_form_is_not_rewritten():
    # the DP is already the fast shape: the replacement (itself) is not
    # measurably faster, so the rewrite gate holds it back
    report = acl.analyze_program("t.py", SURFACE["dp"], opts())
    fn = next(f for f in report["functions"] if f["name"] == "best_assignment")
    dyn = fn["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn.get("rewrite_skipped") == "replacement is not measurably faster"


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("assignment_max_perms"), lib("assignment_max_dp")
    # 12 columns, 5 rows: the permutation tree pays P(12, 5) ~ 95k nodes, the
    # DP one pass over the 4096 column subsets
    for m in (5, 4):
        grid = [[(r * 7 + c * 3) % 10 for c in range(12)] for r in range(m)]
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(grid)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(grid)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) widens the matrix from 2 rows at n = 50 to 5 rows at n = 200
    # over a fixed 12 columns: the permutation tree's costs grow faster than
    # the DP's, and end far higher
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("assignment_max_perms"), spec, [50, 100, 200])
    fast = measure_growth(lib("assignment_max_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
