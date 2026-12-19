"""Tests for set_matrix_zeroes: mark zero rows and columns once, not clear per zero."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "set_matrix_zeroes"
SURFACE = (
    "def zero_out(m):\n"
    "    out = [list(row) for row in m]\n"
    "    for i in range(len(m)):\n"
    "        for j in range(len(m[i])):\n"
    "            if m[i][j] == 0:\n"
    "                for c in range(len(out[i])):\n"
    "                    out[i][c] = 0\n"
    "                for r in range(len(out)):\n"
    "                    if j < len(out[r]):\n"
    "                        out[r][j] = 0\n"
    "    return out\n"
)


def reference(m):
    """Zero rows found by `0 in row`, zero columns through the transpose (Rule 27)."""
    zero_rows = [0 in row for row in m]
    cols = [list(c) for c in zip(*m, strict=False)] if m else []
    zero_cols = [0 in c for c in cols]
    return [
        [0 if zero_rows[i] or zero_cols[j] else v for j, v in enumerate(row)]
        for i, row in enumerate(m)
    ]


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
    ([], []),
    ([[]], [[]]),
    ([[5]], [[5]]),
    ([[0]], [[0]]),
    ([[0, 1], [1, 1]], [[0, 0], [0, 1]]),
    ([[1, 2, 3], [4, 0, 6], [7, 8, 9]], [[1, 0, 3], [0, 0, 0], [7, 0, 9]]),
    ([[1, False], [2, 3]], [[0, 0], [2, 0]]),  # False == 0
    ([[0.0, 1]], [[0, 0]]),  # 0.0 == 0
]


@pytest.mark.parametrize("m, want", HAND)
def test_values_by_hand(m, want):
    assert acl.SPECS[SPEC].oracle(m) == want
    assert reference(m) == want
    assert lib("zeroes_marks")(m) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "m",
    [
        [[], []],
        [[0, 0], [0, 0]],
        [[1, 1], [1, 1]],
        [[float("nan"), 1], [1, 0]],  # NaN is not zero
        [[-0.0, 2], [3, 4]],
        [[1, 0], [2]],  # ragged: column 1 only where it exists
        [[-1, -2], [0, -3]],
    ],
)
def test_edge_cases_match_oracle(m):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((m,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), acl.copy_args((m,))) == ("ok", expected), name


def test_input_is_left_unchanged():
    m = [[0, 1], [1, 1]]
    for name in impls(False):
        lib(name)(m)
        assert m == [[0, 1], [1, 1]], name


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # zeros written while scanning cascade: the written (0, 1) clears column 1
    assert lib("zeroes_cascade_decoy")([[0, 1], [1, 1]]) == [[0, 0], [0, 0]]
    assert acl.SPECS[SPEC].oracle([[0, 1], [1, 1]]) == [[0, 0], [0, 1]]


# -- adversarial: unhashable and odd cells, a seeded dense grid -------------
def test_adversarial_cells():
    rng = random.Random(5)
    pool = (0, 1, [0], (), "0", None, 0.0, False, float("nan"))
    m = [[rng.choice(pool) for _ in range(9)] for _ in range(7)]
    want = reference(m)
    assert lib("zeroes_marks")(acl.copy_args((m,))[0]) == want
    assert lib("zeroes_clear")(acl.copy_args((m,))[0]) == want


# -- growth: one row of zeros, each clears the whole row --------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("zeroes_clear"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("zeroes_marks"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"


# -- wiring: --run identifies the surface form and splices the marks --------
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
    assert dyn["replacement"]["origin"] == "library zeroes_marks"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["zero_out"]([[0, 1], [1, 1]]) == [[0, 0], [0, 1]]
