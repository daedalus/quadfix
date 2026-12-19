"""Tests for the pascal_table problem: Pascal's triangle as an (n + 1) x (n + 1) table, zeros above the diagonal."""

from __future__ import annotations

import argparse
import copy
import math
import operator
import re
import tracemalloc

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "pascal_table"
ORACLE = acl.oracle_pascal_table
SLOW = "pascal_cells"
FAST = "pascal_rows"
SOURCES = [
    (
        (
            "def pascal(n):\n"
            "    C = [[0] * (n + 1) for _ in range(n + 1)]\n"
            "    for i in range(n + 1):\n"
            "        C[i][0] = C[i][i] = 1\n"
            "        for j in range(1, i):\n"
            "            C[i][j] = C[i - 1][j - 1] + C[i - 1][j]\n"
            "    return C\n"
        ),
        "pascal",
        (3,),
        [[1, 0, 0, 0], [1, 1, 0, 0], [1, 2, 1, 0], [1, 3, 3, 1]],
    ),
    (
        (
            "def all_ncr(n):\n"
            "    C = [[0] * (n + 1) for _ in range(n + 1)]\n"
            "    for i in range(n + 1):\n"
            "        C[i][0] = 1\n"
            "        for j in range(1, i + 1):\n"
            "            C[i][j] = C[i - 1][j - 1] + (C[i - 1][j] if j < i else 0)\n"
            "    return C\n"
        ),
        "all_ncr",
        (3,),
        [[1, 0, 0, 0], [1, 1, 0, 0], [1, 2, 1, 0], [1, 3, 3, 1]],
    ),
]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def call(name, args):
    return lib(name)(*copy.deepcopy(args))


def same(got, want):
    # repr, so NaN equals NaN and 1 differs from True
    return repr(got) == repr(want)


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[300, 600, 1200],  # past pascal_rows' n < 256 switch, under CALL_MEMORY
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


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


# -- oracle by hand, from the definition -------------------------------------
HAND = [
    ((0,), [[1]]),
    ((1,), [[1, 0], [1, 1]]),
    ((3,), [[1, 0, 0, 0], [1, 1, 0, 0], [1, 2, 1, 0], [1, 3, 3, 1]]),
]


@pytest.mark.parametrize("args, expected", HAND)
def test_oracle_values_by_hand(args, expected):
    assert ORACLE(*copy.deepcopy(args)) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
EDGE = [(0,), (1,), (2,), (True,), (5,), (255,), (256,), (257,)]


@pytest.mark.parametrize("args", EDGE)
def test_edge_cases_match_oracle(args):
    expected = ORACLE(*copy.deepcopy(args))
    for name in impls(False):
        assert same(call(name, args), expected), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
DECOYS = [("pascal_ragged_decoy", (1,)), ("pascal_short_decoy", (0,))]


@pytest.mark.parametrize("name, args", DECOYS)
def test_decoys_fail_on_their_counterexample(name, args):
    assert not same(call(name, args), ORACLE(*copy.deepcopy(args))), name


# -- adversarial: either side of the 256 cutoff and a size well past it -------------------------------------------------
def adversarial_cases():
    return [(254,), (255,), (256,), (300,)]


def test_adversarial_shapes():
    for args in adversarial_cases():
        expected = ORACLE(*copy.deepcopy(args))
        for name in impls(False):
            assert same(call(name, args), expected), (name, repr(args)[:60])


# -- fallback: inputs the fast path does not take must behave like the scan -------
FALLBACK = [(-1,), (-3,), (2.0,), ("3",)]


@pytest.mark.parametrize("args", FALLBACK)
def test_inexact_inputs_behave_like_the_scan(args):
    got = acl.run_safe(lib(FAST), copy.deepcopy(args))
    want = acl.run_safe(lib(SLOW), copy.deepcopy(args))
    assert same(got, want), (args, got, want)


# -- wiring: --run identifies it, measures it, withholds the rewrite -------------------
@pytest.mark.parametrize("source, fn, args, expected", SOURCES)
def test_identified_but_rewrite_withheld(tmp_path, source, fn, args, expected):
    # rows are n^2 entries either way: a constant factor, no rewrite
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert "rewrite_skipped" in dyn
    assert not out.exists()


def test_replacement_is_faster_on_a_large_input():
    args = (600,)
    expected = call(SLOW, args)
    assert same(call(FAST, args), expected)
    _, _, t_slow, t_fast = race(lambda: call(SLOW, args), lambda: call(FAST, args))
    assert t_fast < t_slow


ROWS_MARGIN = 1.15  # the triangle-only rows measured 1.3-1.5x at n = 600; the padded form 1.0-1.2x
# min of 3 (~12 ms each) failed on CI 3.11 at 1.08x and 0.88x; locally 0.62-0.65x on 3.11-3.13
ROWS_REPEATS = 15


def test_regression_rows_skip_the_zero_triangle():
    # CI 3.11/3.12/3.14 timed pascal_rows slower than the cell loop at n = 600:
    # it added across the zero padding, 0 + 0 over the zero triangle included
    args = (600,)
    _, _, t_slow, t_fast = race(
        lambda: call(SLOW, args), lambda: call(FAST, args), repeats=ROWS_REPEATS
    )
    assert t_fast * ROWS_MARGIN < t_slow


def comb_table(n):
    # independent of the code under test: math.comb(i, j) is 0 above the diagonal
    return [[math.comb(i, j) for j in range(n + 1)] for i in range(n + 1)]


def test_regression_rows_adds_only_the_triangle(monkeypatch):
    # CI 3.11/3.12: pascal_rows lost to the cell loop at n = 600. It added across
    # the zero padding (n adds a row, twice the cell loop's) and built 3 lists a row.
    n = 300
    assert same(comb_table(n), ORACLE(n))  # control: the independent side is right
    calls = []
    real = operator.add

    def counting(a, b):
        calls.append(None)
        return real(a, b)

    monkeypatch.setattr(operator, "add", counting)
    assert same(call(FAST, (n,)), comb_table(n))
    # one add per interior cell: row i has i - 1 of them
    assert len(calls) == n * (n - 1) // 2


def test_regression_timing_sizes_clear_the_rows_cutover():
    # 3.12 CI rewrote pascal: sizes 250..1000 straddled pascal_rows' n < 256
    # switch, and its constant-factor gain read as a 0.3 lower slope.
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == FAST)
    cutover = int(re.search(r"n < (\d+)", src).group(1))
    assert min(opts().time_sizes) > cutover


def test_regression_timing_sizes_fit_the_memory_cap():
    # CI flaked on pascal: n = 2000 peaks near CALL_MEMORY, so the call either
    # hit MemoryError or squeezed in slowly late in the run, tipping the slope.
    fn = acl.load(SOURCES[0][0], "pascal")
    tracemalloc.start()
    try:
        fn(max(opts().time_sizes))
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert peak < acl.CALL_MEMORY // 2
