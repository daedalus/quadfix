"""Tests for determinant: Gaussian elimination (Bareiss) instead of the Leibniz sum."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "determinant"
SURFACE = (
    "def det(a):\n"
    "    import itertools\n"
    "    n = len(a)\n"
    "    total = 0\n"
    "    for p in itertools.permutations(range(n)):\n"
    "        s = 1\n"
    "        for i in range(n):\n"
    "            for j in range(i + 1, n):\n"
    "                if p[i] > p[j]:\n"
    "                    s = -s\n"
    "        for i in range(n):\n"
    "            s *= a[i][p[i]]\n"
    "        total += s\n"
    "    return total\n"
)
COFACTOR = (
    "def cofactor(a):\n"
    "    if not a:\n"
    "        return 1\n"
    "    total = 0\n"
    "    for j in range(len(a)):\n"
    "        minor = [row[:j] + row[j + 1 :] for row in a[1:]]\n"
    "        total += (-1) ** j * a[0][j] * cofactor(minor)\n"
    "    return total\n"
)


def reference(a):
    """det A by cofactor expansion along the first row (Rule 27): no permutations."""
    if not a:
        return 1
    return sum(
        (-1) ** j * a[0][j] * reference([r[:j] + r[j + 1 :] for r in a[1:]]) for j in range(len(a))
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
    ([], 1),  # the empty product
    ([[7]], 7),
    ([[-3]], -3),
    ([[1, 2], [3, 4]], -2),  # 1*4 - 2*3
    ([[0, 1], [1, 0]], -1),  # one row swap
    ([[2, 4], [1, 2]], 0),  # dependent rows
    ([[0, 0], [0, 5]], 0),  # a zero column: no pivot
    ([[2, 0, 0], [0, 3, 0], [0, 0, 4]], 24),
    ([[0, 0, 1], [0, 1, 0], [1, 0, 0]], -1),  # the anti-diagonal of 3
    ([[1, 2, 3], [4, 5, 6], [7, 8, 10]], -3),
]


@pytest.mark.parametrize("a, want", HAND)
def test_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(a) == want
    assert reference(a) == want
    assert lib("det_bareiss")(a) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [[0]],
        [[True]],  # 1 == True: an exact int
        [[True, False], [True, True]],
        [[-1, -1], [-1, -1]],  # all equal
        [[0.5, 1], [2, 3]],  # float cells: the guarded sum
        [[1, 2]],  # not square: the guarded sum
        [[1], [2]],  # too few columns: IndexError either way
    ],
)
def test_edge_cases_match_reference_sum(a):
    expected = acl.run_safe(lib("det_leibniz"), acl.copy_args((a,)))
    for name in impls(False):
        assert acl.run_safe(lib(name), acl.copy_args((a,))) == expected, name


def test_input_is_left_unchanged():
    a = [[0, 1, 2], [3, 4, 5], [6, 7, 9]]
    lib("det_bareiss")(a)
    assert a == [[0, 1, 2], [3, 4, 5], [6, 7, 9]]


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # a row swap without the sign flip: the swap matrix comes out as +1
    assert lib("det_noswap_sign_decoy")([[0, 1], [1, 0]]) == 1
    assert acl.SPECS[SPEC].oracle([[0, 1], [1, 0]]) == -1


# -- adversarial: an int subclass, and seeded matrices with pivots to find ---
class Odd(int):
    def __mul__(self, other):
        return int(self) * int(other) + 1

    __rmul__ = __mul__


def test_adversarial_int_subclass_and_seeded_matrices():
    a = [[Odd(2), 1], [1, 1]]
    assert lib("det_bareiss")(a) == lib("det_leibniz")(a)
    rng = random.Random(7)
    for _ in range(200):
        n = rng.randint(0, 6)
        # many zeros: pivots must be searched, singular matrices are common
        a = [[rng.choice((0, 0, 0, -1, 1, 2, 10**30)) for _ in range(n)] for _ in range(n)]
        assert lib("det_bareiss")(a) == reference(a), a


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
    got = acl.run_safe(lib(name), (a,))
    return log, got[0], getattr(got[1], "name", got[1])


@pytest.mark.parametrize("n", [0, 1, 2])
def test_adversarial_unrolled_sum_makes_the_same_calls(n):
    assert run_logged("det_bareiss", n) == run_logged("det_leibniz", n)


# -- growth: the d! Leibniz terms against d^3 elimination steps -------------
def test_growth_slow_steep_fast_flat():
    spec = acl.SPECS[SPEC]
    # dimensions 3..6: below 3 x 3 both run the Leibniz sum
    slow = measure_growth(lib("det_leibniz"), spec, [100, 200, 400, 800])
    fast = measure_growth(lib("det_bareiss"), spec, [100, 200, 400, 800])
    assert slow.label == "~n^2"
    assert fast.slope < slow.slope / 2


# -- wiring: --run identifies the surface forms and splices the elimination -
def test_cofactor_expansion_is_identified():
    ns: dict = {}
    exec(compile(COFACTOR, "cofactor", "exec"), ns)  # noqa: S102
    assert acl.identify(ns["cofactor"], 3_000_000)[0] == SPEC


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
    assert dyn["replacement"]["origin"] == "library det_bareiss"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["det"]([[1, 2, 3], [4, 5, 6], [7, 8, 10]]) == -3
