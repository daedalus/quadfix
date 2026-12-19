"""Tests for submatrix_sum_k: row pairs + prefix-sum counts instead of every rectangle."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "submatrix_sum_k"
SURFACE = (
    "def count(m, k):\n"
    "    rows = len(m)\n"
    "    cols = len(m[0]) if rows else 0\n"
    "    n = 0\n"
    "    for top in range(rows):\n"
    "        sums = [0] * cols\n"
    "        for bottom in range(top, rows):\n"
    "            for j in range(cols):\n"
    "                sums[j] += m[bottom][j]\n"
    "            for left in range(cols):\n"
    "                s = 0\n"
    "                for right in range(left, cols):\n"
    "                    s += sums[right]\n"
    "                    if s == k:\n"
    "                        n += 1\n"
    "    return n\n"
)


def reference(m, k):
    """Every rectangle listed as a pair of row ranges and column ranges (Rule 27)."""
    rows = len(m)
    cols = len(m[0]) if rows else 0
    row_spans = list(itertools.combinations(range(rows + 1), 2))
    col_spans = list(itertools.combinations(range(cols + 1), 2))
    return sum(
        1
        for (t, b), (lo, hi) in itertools.product(row_spans, col_spans)
        if sum(sum(r[lo:hi]) for r in m[t:b]) == k
    )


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


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    ([], 0, 0),
    ([[]], 0, 0),  # no non-empty rectangle
    ([[1]], 1, 1),
    ([[1]], 0, 0),
    ([[0, 0]], 0, 3),  # [0], [0], [0, 0]
    ([[1, -1], [-1, 1]], 0, 5),  # two rows, two columns, the whole
    ([[1, 2], [3, 4]], 10, 1),
    ([[True, 1]], 2, 1),  # 1 == True
]


@pytest.mark.parametrize("m, k, want", HAND)
def test_values_by_hand(m, k, want):
    assert acl.SPECS[SPEC].oracle(m, k) == want
    assert reference(m, k) == want
    assert lib("submat_prefix_counts")(m, k) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([[], []], 0),
        ([[0], [0], [0]], 0),  # tall: the transposed path
        ([[-1, -1, -1]], -2),
        ([[2, 2], [2, 2]], 4),
        ([[1, 2]], 3.0),  # a float k: the guarded scan
        ([[1, 2]], True),  # a bool k: 1 == True
        ([[1, 2], [3]], 1),  # ragged: the guarded scan
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.run_safe(lib("submat_pairs"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == expected, name


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # the empty prefix never counted: a rectangle starting at column 0 is missed
    assert lib("submat_noseed_decoy")([[1]], 1) == 0
    assert acl.SPECS[SPEC].oracle([[1]], 1) == 1


# -- adversarial: an int subclass that redefines + takes the guarded scan ---
class Odd(int):
    def __add__(self, other):
        return int(self) + int(other) + 1

    __radd__ = __add__


def test_adversarial_int_subclass_and_seeded_grids():
    m = [[Odd(1), 0], [0, 1]]
    assert lib("submat_prefix_counts")(m, 1) == lib("submat_pairs")(m, 1)
    rng = random.Random(11)
    for _ in range(40):
        r, c = rng.randint(1, 5), rng.randint(1, 5)
        g = [[rng.randint(-2, 2) for _ in range(c)] for _ in range(r)]
        k = rng.randint(-2, 2)
        assert lib("submat_prefix_counts")(g, k) == reference(g, k)


# -- growth: one row of zeros, k = 0 - every column pair counts -------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("submat_pairs"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("submat_prefix_counts"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"


# -- wiring: --run identifies the surface form and splices the prefix counts -
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library submat_prefix_counts"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["count"]([[1, -1], [-1, 1]], 0) == 5
