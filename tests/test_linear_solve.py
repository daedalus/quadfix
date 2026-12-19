"""Tests for linear_solve: Gauss-Jordan elimination instead of Cramer's rule."""

from __future__ import annotations

import argparse
import random
from fractions import Fraction as Fr

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "linear_solve"
SURFACE = (
    "def solve(a, b):\n"
    "    from fractions import Fraction\n"
    "    from itertools import permutations\n"
    "\n"
    "    def det(m):\n"
    "        n = len(m)\n"
    "        total = 0\n"
    "        for p in permutations(range(n)):\n"
    "            s = 1\n"
    "            for i in range(n):\n"
    "                for j in range(i + 1, n):\n"
    "                    if p[i] > p[j]:\n"
    "                        s = -s\n"
    "            for i in range(n):\n"
    "                s *= m[i][p[i]]\n"
    "            total += s\n"
    "        return total\n"
    "\n"
    "    d = det(a)\n"
    "    if d == 0:\n"
    "        return None\n"
    "    return [\n"
    "        Fraction(det([r[:i] + [b[k]] + r[i + 1 :] for k, r in enumerate(a)]), d)\n"
    "        for i in range(len(a))\n"
    "    ]\n"
)


def reference(a, b):
    """x of A x = b by Gaussian elimination over Fractions (Rule 27): no determinants."""
    n = len(a)
    m = [[Fr(v) for v in row] + [Fr(b[i])] for i, row in enumerate(a)]
    for k in range(n):
        p = next((r for r in range(k, n) if m[r][k] != 0), None)
        if p is None:
            return None
        m[k], m[p] = m[p], m[k]
        for i in range(k + 1, n):
            f = m[i][k] / m[k][k]
            m[i] = [x - f * y for x, y in zip(m[i], m[k], strict=True)]
    x = [Fr(0)] * n
    for i in reversed(range(n)):
        x[i] = (m[i][n] - sum(m[i][j] * x[j] for j in range(i + 1, n))) / m[i][i]
    return x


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
    ([], [], []),
    ([[2]], [3], [Fr(3, 2)]),
    ([[0]], [1], None),  # singular
    ([[2, 1], [1, 3]], [3, 5], [Fr(4, 5), Fr(7, 5)]),
    ([[0, 1], [1, 0]], [1, 2], [2, 1]),  # a zero pivot: a swap, not singular
    ([[1, 2], [2, 4]], [1, 2], None),  # dependent rows: no unique solution
    ([[1, 1, 1], [0, 2, 5], [2, 5, -1]], [6, -4, 27], [5, 3, -2]),
]


@pytest.mark.parametrize("a, b, want", HAND)
def test_values_by_hand(a, b, want):
    assert acl.SPECS[SPEC].oracle(a, b) == want
    assert reference(a, b) == want
    assert lib("solve_gauss_jordan")(a, b) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([[0, 0], [0, 0]], [0, 0]),  # all equal, singular
        ([[True, False], [True, True]], [True, 2]),  # 1 == True: exact ints
        ([[-3, -1], [-1, -3]], [-4, -4]),
        ([[0.5]], [1]),  # float cells: Cramer's rule
        ([[1]], [0.5]),  # float right-hand side: Cramer's rule
        ([[1, 2]], [1]),  # not square: Cramer's rule
        ([[1, 0], [0, 1]], [1]),  # b too short: IndexError either way
    ],
)
def test_edge_cases_match_cramer(args):
    expected = acl.run_safe(lib("solve_cramer"), acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), acl.copy_args(args)) == expected, name


def test_inputs_are_left_unchanged():
    a, b = [[0, 1], [2, 3]], [4, 5]
    lib("solve_gauss_jordan")(a, b)
    assert (a, b) == ([[0, 1], [2, 3]], [4, 5])


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # a zero pivot read as singular, with no row swap tried
    assert lib("solve_zero_pivot_decoy")([[0, 1], [1, 0]], [1, 2]) is None
    assert acl.SPECS[SPEC].oracle([[0, 1], [1, 0]], [1, 2]) == [2, 1]


# -- adversarial: an int subclass, and seeded zero-heavy systems -------------
class Odd(int):
    def __mul__(self, other):
        return int(self) * int(other) + 1

    __rmul__ = __mul__


def test_adversarial_int_subclass_and_seeded_systems():
    a, b = [[Odd(2), 1], [1, 1]], [1, 2]
    assert lib("solve_gauss_jordan")(a, b) == lib("solve_cramer")(a, b)
    rng = random.Random(11)
    for _ in range(200):
        n = rng.randint(0, 6)
        a = [[rng.choice((0, 0, 0, -1, 1, 3, 10**30)) for _ in range(n)] for _ in range(n)]
        b = [rng.randint(-5, 5) for _ in range(n)]
        assert lib("solve_gauss_jordan")(a, b) == reference(a, b), (a, b)


class Rec:
    """A cell that logs every operation on it: an unrolled form must make the
    same calls in the same order as the loop it replaces."""

    def __init__(self, log, name):
        self.log, self.name = log, name

    def _op(self, op, other):
        other = getattr(other, "name", other)
        self.log.append((op, self.name, other))
        return Rec(self.log, f"({self.name} {op} {other})")

    def __mul__(self, other):
        return self._op("*", other)

    def __rmul__(self, other):
        return self._op("r*", other)

    def __imul__(self, other):
        return self._op("*=", other)

    def __add__(self, other):
        return self._op("+", other)

    def __radd__(self, other):
        return self._op("r+", other)

    def __iadd__(self, other):
        return self._op("+=", other)

    def __eq__(self, other):
        self.log.append(("==", self.name, other))
        return False

    __hash__ = None


def run_logged(name, n):
    log: list = []
    a = [[Rec(log, f"a{i}{j}") for j in range(n)] for i in range(n)]
    b = [Rec(log, f"b{i}") for i in range(n)]
    return log, acl.run_safe(lib(name), (a, b))


@pytest.mark.parametrize("n", [0, 1])
def test_adversarial_unrolled_cramer_makes_the_same_calls(n):
    # Fraction rejects the logged cells: both raise TypeError after the same calls
    assert run_logged("solve_gauss_jordan", n) == run_logged("solve_cramer", n)


# -- growth: d + 1 Leibniz sums against d^3 elimination steps ---------------
def test_growth_slow_steep_fast_flat():
    spec = acl.SPECS[SPEC]
    # dimensions 3..6: below 2 x 2 both run Cramer's rule
    slow = measure_growth(lib("solve_cramer"), spec, [200, 400, 800, 1600])
    fast = measure_growth(lib("solve_gauss_jordan"), spec, [200, 400, 800, 1600])
    assert slow.label == "~n^2"
    assert fast.slope < slow.slope / 2


# -- wiring: --run identifies Cramer's rule and splices the elimination -----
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
    assert dyn["replacement"]["origin"] == "library solve_gauss_jordan"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["solve"]([[2, 1], [1, 3]], [3, 5]) == [Fr(4, 5), Fr(7, 5)]
