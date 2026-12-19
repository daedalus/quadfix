"""Tests for banded_solve: band-limited elimination instead of dense Gaussian elimination."""

from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction as Fr

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "banded_solve"
FAST = "band_elimination"
SURFACE = (
    "def gauss(m, rhs):\n"
    "    n = len(m)\n"
    "    a = [list(row) for row in m]\n"
    "    r = list(rhs)\n"
    "    for i in range(n):\n"
    "        for k in range(i + 1, n):\n"
    "            f = a[k][i] / a[i][i]\n"
    "            for j in range(i, n):\n"
    "                a[k][j] -= f * a[i][j]\n"
    "            r[k] -= f * r[i]\n"
    "    x = [0] * n\n"
    "    for i in reversed(range(n)):\n"
    "        s = r[i]\n"
    "        for j in range(i + 1, n):\n"
    "            s -= a[i][j] * x[j]\n"
    "        x[i] = s / a[i][i]\n"
    "    return x\n"
)


def reference(A, d):
    """The exact solution, Gauss-Jordan over Fractions (Rule 27): no floats."""
    n = len(A)
    M = [[Fr(v) for v in row] + [Fr(d[i])] for i, row in enumerate(A)]
    for i in range(n):
        M[i] = [v / M[i][i] for v in M[i]]
        for k in range(n):
            if k != i:
                M[k] = [a - M[k][i] * b for a, b in zip(M[k], M[i], strict=True)]
    return [row[n] for row in M]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


def shown(behaviour):
    """run_safe output with NaN as a mark: NaN equals NaN. -0.0 == 0.0, as quadfix
    compares behaviour: the skipped dense steps may flip the sign of a zero."""
    kind, value = behaviour
    if not isinstance(value, list):
        return (kind, value)
    return (kind, ["nan" if v != v else v for v in value])


def band(n, lo, hi, rng):
    """A diagonally dominant n x n float matrix with lo bands below, hi above."""
    A = [[rng.uniform(-1, 1) if -lo <= j - i <= hi else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        A[i][i] = rng.choice((-1, 1)) * rng.uniform(lo + hi + 2, lo + hi + 3)
    return A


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


def test_spec_cases_reach_the_band_path():
    # the random cases hold systems from the band path's cutoff up, or verify
    # would only ever check the dense fallback
    _exhaustive, cases = acl.SPECS[SPEC].cases()
    assert any(len(A) >= 16 for (A, _d), _want in cases)


# -- hand values (Rule 27): every step exact in binary floats ----------------
HAND = [
    (([], []), []),
    (([[2]], [3]), [1.5]),
    (([[2, 1], [1, 2]], [3, 3]), [1.0, 1.0]),  # f = 0.5, pivot 1.5
    (([[1, 1, 0], [0, 2, 1], [0, 0, 4]], [3, 5, 4]), [1.0, 2.0, 1.0]),  # upper bidiagonal
    (([[1, 1], [0, 1]], [0, 1]), [-1.0, 1.0]),  # one band above, none below
]


@pytest.mark.parametrize("args, want", HAND)
def test_values_by_hand(args, want):
    assert acl.SPECS[SPEC].oracle(*args) == want
    assert lib(FAST)(*args) == want


def test_dyadic_band_system_is_exact():
    # 2 x[i] + x[i + 1] = 3: every x[i] is dyadic, so the floats are the exact
    # Fractions; 20 rows take the band path
    n = 20
    A = [[2 if j == i else 1 if j == i + 1 else 0 for j in range(n)] for i in range(n)]
    d = [3] * n
    assert lib(FAST)(A, d) == reference(A, d)


def test_seeded_systems_match_the_exact_solution_closely():
    rng = random.Random(13)
    for _ in range(40):
        n = rng.randint(16, 24)
        A = band(n, rng.randint(0, 3), rng.randint(0, 3), rng)
        d = [rng.uniform(-1, 1) for _ in range(n)]
        got = lib(FAST)(A, d)
        for x, y in zip(got, reference(A, d), strict=True):
            assert math.isclose(x, y, rel_tol=1e-12, abs_tol=1e-12)


# -- edge cases (Rule 29): each one must behave exactly as the dense form ---
PAD_ROWS = 16  # identity-like rows appended to reach the band path (16 rows and up)
PAD_DIAG = 4  # diagonal of each appended row
PAD_RHS = 1  # right side of each appended row


def padded(A, d, extra):
    """A as the top-left block of a block-diagonal system with extra rows."""
    n = len(A)
    rows = [list(row) + [0] * extra for row in A]
    rows += [[0] * (n + k) + [PAD_DIAG] + [0] * (extra - k - 1) for k in range(extra)]
    return rows, list(d) + [PAD_RHS] * extra


NAN, INF = float("nan"), float("inf")


@pytest.mark.parametrize(
    "A, d",
    [
        ([[0]], [1]),  # a zero pivot: ZeroDivisionError
        ([[1, 1], [1, 1]], [1, 1]),  # all equal: a zero pivot after one step
        ([[0.0, 1], [1, 1]], [1, 1]),
        ([[2, 1], [1, NAN]], [1, 1]),  # NaN
        ([[2, INF], [0, 3]], [1, 1]),  # inf
        ([[2, 1], [1, 3]], [NAN, 1]),  # NaN on the right side
        ([[2, 1], [1, 3]], [1, INF]),
        ([[2, -0.0], [-0.0, 3]], [-0.0, 1]),  # signed zeros
        ([[True, False], [True, 3]], [1, True]),  # 1 == True
        ([[10**400, 1], [1, 3]], [1, 1]),  # an int too big for a float
        ([[3, 0], [0, 1806683026058687410]], [1, 2810320510926836358]),  # ints past 2^53
        ([[1e-300, 1e300], [1e300, 1]], [1, 1]),  # finite cells, overflowing steps
        ([[-2, 1], [1, -2]], [-1, -1]),  # negative values
        ([[2, None], [0, 1]], [1, 1]),  # a falsy non-number: TypeError either way
        ([[2, 1], [1]], [1, 1]),  # a short row: IndexError either way
        ([[2, 1, 9], [1, 3, 9]], [1, 1]),  # a long row: the extra column is never read
        ([[2, 1], [1, 3]], [1, 1, 7]),  # a long right side: the extra value is never read
        (((2, 1), (1, 3)), (1, 1)),  # tuples
    ],
)
@pytest.mark.parametrize("extra", [0, PAD_ROWS])
def test_edge_cases_match_dense_elimination(A, d, extra):
    args = padded(A, d, extra)
    expected = shown(acl.run_safe(lib("band_dense"), acl.copy_args(args)))
    for name in impls(False):
        assert shown(acl.run_safe(lib(name), acl.copy_args(args))) == expected, name


def test_inputs_are_left_unchanged():
    rng = random.Random(3)
    A = band(18, 2, 1, rng)
    d = [rng.uniform(-1, 1) for _ in range(18)]
    A0, d0 = [list(row) for row in A], list(d)
    lib(FAST)(A, d)
    assert (A, d) == (A0, d0)


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # the decoy bounds the columns by the lower bandwidth (0), dropping the band above
    args = ([[1, 1], [0, 1]], [0, 1])
    assert lib("band_lower_width_decoy")(*args) == [0.0, 1.0]
    assert acl.SPECS[SPEC].oracle(*args) == [-1.0, 1.0]


# -- adversarial: seeded float systems, bit for bit up to the sign of a zero --
def test_adversarial_seeded_floats_bit_for_bit():
    rng = random.Random(17)
    pool = (0, 0, 0, 0.0, -0.0, 1, -1, 0.1, 0.3, -0.7, 2.5, 1e-9, 1e9, 2**53, NAN, INF, True)
    for _ in range(300):
        n = rng.randint(16, 20)
        lo, hi = rng.randint(0, 4), rng.randint(0, 4)
        A = [[rng.choice(pool) if -lo <= j - i <= hi else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            A[i][i] = rng.choice((3, 4, 5.5, -3.3, 7, 1e9, 1e-300, 0))
        d = [rng.choice(pool) for _ in range(n)]
        want = shown(acl.run_safe(lib("band_dense"), acl.copy_args((A, d))))
        assert shown(acl.run_safe(lib(FAST), acl.copy_args((A, d)))) == want


@pytest.mark.parametrize("lo, hi", [(19, 19), (18, 18), (10, 10), (0, 19), (19, 0), (5, 5)])
def test_adversarial_band_widths_bit_for_bit(lo, hi):
    # full, corners zero, half, upper and lower triangular: each width either
    # falls back to dense or runs the band path, with the dense result
    rng = random.Random(lo * 31 + hi)
    A = band(20, lo, hi, rng)
    A[19][19 - lo] = 0.5  # a far cell on the last row only, found by the scan
    d = [rng.uniform(-1, 1) for _ in range(20)]
    want = shown(acl.run_safe(lib("band_dense"), acl.copy_args((A, d))))
    assert shown(acl.run_safe(lib(FAST), acl.copy_args((A, d)))) == want


class Odd(int):
    """An int subclass with its own division: not a plain int, so the dense form."""

    def __rtruediv__(self, other):
        return 0.5


def test_adversarial_int_subclass_takes_the_dense_form():
    A, d = padded([[Odd(2), 1], [1, 3]], [1, 1], PAD_ROWS)
    want = shown(acl.run_safe(lib("band_dense"), acl.copy_args((A, d))))
    assert shown(acl.run_safe(lib(FAST), acl.copy_args((A, d)))) == want


# -- growth: d^3 dense steps against d band steps, n cells -------------------
def test_growth_slow_steep_fast_flat():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("band_dense"), spec, [400, 1600, 6400])
    fast = measure_growth(lib(FAST), spec, [400, 1600, 6400])
    assert slow.slope >= 1.25
    assert fast.slope < slow.slope / 1.25


# -- wiring: --run identifies the dense form and splices the band elimination --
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
    assert dyn["replacement"]["origin"] == f"library {FAST}"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["gauss"]([[2, 1], [1, 2]], [3, 3]) == [1.0, 1.0]
