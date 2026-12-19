"""Tests for tridiagonal_solve: the Thomas algorithm instead of dense Gaussian elimination."""

from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction as Fr

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "tridiagonal_solve"
SURFACE = (
    "def tri(lo, diag, up, rhs):\n"
    "    n = len(rhs)\n"
    "    m = [[0] * n for _ in range(n)]\n"
    "    for i in range(n):\n"
    "        m[i][i] = diag[i]\n"
    "        if i > 0:\n"
    "            m[i][i - 1] = lo[i]\n"
    "        if i < n - 1:\n"
    "            m[i][i + 1] = up[i]\n"
    "    r = list(rhs)\n"
    "    for i in range(n):\n"
    "        for k in range(i + 1, n):\n"
    "            f = m[k][i] / m[i][i]\n"
    "            for j in range(i, n):\n"
    "                m[k][j] -= f * m[i][j]\n"
    "            r[k] -= f * r[i]\n"
    "    x = [0] * n\n"
    "    for i in reversed(range(n)):\n"
    "        s = r[i]\n"
    "        for j in range(i + 1, n):\n"
    "            s -= m[i][j] * x[j]\n"
    "        x[i] = s / m[i][i]\n"
    "    return x\n"
)


def reference(a, b, c, d):
    """The exact solution, Thomas over Fractions (Rule 27): no floats, no dense matrix."""
    n = len(d)
    cp, dp = [Fr(0)] * n, [Fr(0)] * n
    for i in range(n):
        den = Fr(b[i]) - (Fr(a[i]) * cp[i - 1] if i else 0)
        cp[i] = Fr(c[i]) / den if i < n - 1 else Fr(0)
        dp[i] = (Fr(d[i]) - (Fr(a[i]) * dp[i - 1] if i else 0)) / den
    x = [Fr(0)] * n
    for i in reversed(range(n)):
        x[i] = dp[i] - (cp[i] * x[i + 1] if i < n - 1 else 0)
    return x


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


# -- hand values (Rule 27): every step exact in binary floats ----------------
HAND = [
    (([], [], [], []), []),
    (([0], [2], [0], [3]), [1.5]),
    (([0, 1], [2, 2], [1, 0], [3, 3]), [1.0, 1.0]),  # f = 0.5, pivot 1.5
    (([0, 0, 0], [1, 2, 4], [1, 1, 0], [3, 5, 4]), [1.0, 2.0, 1.0]),  # upper bidiagonal
    (([0, 0], [3, 2], [1, 0], [2, -1]), [2.5 / 3, -0.5]),  # x0 = (2 - 1 * -0.5) / 3
]


@pytest.mark.parametrize("args, want", HAND)
def test_values_by_hand(args, want):
    assert acl.SPECS[SPEC].oracle(*args) == want
    assert lib("tri_thomas")(*args) == want


def test_seeded_systems_match_the_exact_solution_closely():
    rng = random.Random(13)
    for _ in range(100):
        n = rng.randint(1, 8)
        a, c, d = ([rng.uniform(-1, 1) for _ in range(n)] for _ in range(3))
        b = [rng.choice((-1, 1)) * rng.uniform(3, 5) for _ in range(n)]
        got = lib("tri_thomas")(a, b, c, d)
        for x, y in zip(got, reference(a, b, c, d), strict=True):
            assert math.isclose(x, y, rel_tol=1e-12, abs_tol=1e-12)


# -- edge cases (Rule 29): each one must behave exactly as the dense form ---
PAD_ROWS = 4  # rows appended to reach the Thomas path (5 rows and up)
PAD = (1, 4, 1, 1)  # a, b, c, d of each appended row: diagonally dominant


@pytest.mark.parametrize(
    "args",
    [
        ([0], [0], [0], [1]),  # a zero pivot: ZeroDivisionError
        ([0, 1], [1, 1], [1, 0], [1, 1]),  # a zero pivot after one step
        ([0, 0], [0.0, 1], [1, 0], [1, 1]),
        ([0, 1], [2, float("nan")], [1, 0], [1, 1]),  # NaN
        ([0, 1], [2, 3], [float("inf"), 0], [1, 1]),  # inf
        ([0, -0.0], [2, 3], [-0.0, 0], [-0.0, 1]),  # signed zeros
        ([0, True], [True, 3], [False, 0], [1, True]),  # 1 == True
        ([0, 1], [10**400, 3], [1, 0], [1, 1]),  # an int too big for a float
        ([0, 1e300], [1e-300, 1], [1e300, 0], [1, 1]),  # finite cells, overflowing steps
        ([0, 1], [2, 3], [1], [1, 1]),  # short super band: IndexError either way
        ([0], [2, 3], [1, 0], [1, 1]),  # short sub band: IndexError either way
        ([5, 1], [2, 3], [1, 7], [1, 1]),  # a[0] and c[-1] are never read
        ((0, 1), (2, 3), (1, 0), (1, 1)),  # tuples
    ],
)
@pytest.mark.parametrize("extra", [0, PAD_ROWS])
def test_edge_cases_match_dense_elimination(args, extra):
    # extra rows appended: from 5 rows tri_thomas takes the Thomas path
    args = tuple(list(band) + [fill] * extra for band, fill in zip(args, PAD, strict=True))
    expected = shown(acl.run_safe(lib("tri_dense"), acl.copy_args(args)))
    for name in impls(False):
        assert shown(acl.run_safe(lib(name), acl.copy_args(args))) == expected, name


def test_inputs_are_left_unchanged():
    args = ([0, 1, 2], [5, 6, 7], [1, 2, 0], [1, 2, 3])
    lib("tri_thomas")(*args)
    assert args == ([0, 1, 2], [5, 6, 7], [1, 2, 0], [1, 2, 3])


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # the textbook order c'[i] = c[i] / p[i] rounds differently from the dense form
    args = ([0, 0], [3, 2], [1, 0], [2, -1])
    assert lib("tri_textbook_decoy")(*args) == [0.8333333333333333, -0.5]
    assert acl.SPECS[SPEC].oracle(*args) == [0.8333333333333334, -0.5]


# -- adversarial: seeded float systems, bit for bit up to the sign of a zero --
def test_adversarial_seeded_floats_bit_for_bit():
    rng = random.Random(17)
    pool = (0, 0.0, -0.0, 1, -1, 0.1, 0.3, -0.7, 2.5, 1e-9, 1e9)
    for _ in range(500):
        n = rng.randint(0, 7)
        a, c, d = ([rng.choice(pool) for _ in range(n)] for _ in range(3))
        b = [rng.choice((3, 4, 5.5, -3.3, 1e9, 0, 0.1)) for _ in range(n)]
        args = (a, b, c, d)
        want = shown(acl.run_safe(lib("tri_dense"), acl.copy_args(args)))
        assert shown(acl.run_safe(lib("tri_thomas"), acl.copy_args(args))) == want, args


# -- growth: d^3 dense steps against d Thomas steps, n cells ----------------
def test_growth_slow_steep_fast_flat():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("tri_dense"), spec, [100, 400, 1600, 6400])
    fast = measure_growth(lib("tri_thomas"), spec, [100, 400, 1600, 6400])
    assert slow.slope >= 1.25
    assert fast.slope < slow.slope / 2


# -- wiring: --run identifies the dense form and splices the Thomas sweep ---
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
    assert dyn["replacement"]["origin"] == "library tri_thomas"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["tri"]([0, 1], [2, 2], [1, 0], [3, 3]) == [1.0, 1.0]
