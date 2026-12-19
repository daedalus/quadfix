"""Tests for matrix_trace: walk the diagonal instead of scanning every cell."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "matrix_trace"
SURFACE = (
    "def trace(m):\n"
    "    total = 0\n"
    "    for i in range(len(m)):\n"
    "        for j in range(len(m[i])):\n"
    "            if i == j:\n"
    "                total += m[i][j]\n"
    "    return total\n"
)


def reference(m):
    """Diagonal of the transpose, built by zip (Rule 27); rectangles only."""
    cols = [list(c) for c in zip(*m, strict=False)]
    total = 0
    for i, col in enumerate(cols):
        if i < len(col):
            total += col[i]
    return total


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
    ([], 0),
    ([[]], 0),
    ([[7]], 7),
    ([[1, 2], [3, 4]], 5),
    ([[1, 2, 3]], 1),  # wide: one diagonal cell
    ([[1], [2], [3]], 1),  # tall: one diagonal cell
    ([[-1, 9], [9, -2]], -3),
    ([[True, 0], [0, True]], 2),  # 1 == True
]


@pytest.mark.parametrize("m, want", HAND)
def test_values_by_hand(m, want):
    assert acl.SPECS[SPEC].oracle(m) == want
    assert reference(m) == want
    assert lib("trace_diagonal")(m) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "m",
    [
        [[], []],
        [[1], []],  # a row too short for the diagonal
        [[], [1, 2]],
        [[-0.0]],
        [[0.1, 0], [0, 0.2], [0, 0, 0.3]],  # float order: same as the scan
        [[0, 0], [0, 0]],
    ],
)
def test_edge_cases_match_oracle(m):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args((m,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), (m,)) == ("ok", expected), name


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # every row assumed to reach the diagonal: [[]] raises instead of giving 0
    assert acl.run_safe(lib("trace_square_decoy"), ([[]],))[0] != "ok"
    assert acl.SPECS[SPEC].oracle([[]]) == 0


# -- adversarial: unaddable cells off the diagonal are never read -----------
def test_adversarial_off_diagonal_never_read():
    m = [[1, "x", None], [[0], 2, {}], [object(), (), 3]]
    assert lib("trace_diagonal")(m) == lib("trace_scan")(m) == 6


# -- growth: every cell vs the diagonal --------------------------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("trace_scan"), spec, [50, 100, 200])
    fast = measure_growth(lib("trace_diagonal"), spec, [50, 100, 200])
    assert slow.label == "~n^2"
    assert fast.label == "~n"


# -- wiring: --run identifies the surface form and splices the diagonal walk -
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
    assert dyn["replacement"]["origin"] == "library trace_diagonal"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["trace"]([[1, 2], [3, 4]]) == 5
