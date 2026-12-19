"""Tests for matrix_power: repeated squaring instead of k multiplications."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "matrix_power"
SURFACE = (
    "def power(a, k):\n"
    "    n = len(a)\n"
    "    r = [[1 if i == j else 0 for j in range(n)] for i in range(n)]\n"
    "    for _ in range(k):\n"
    "        c = [[0] * n for _ in range(n)]\n"
    "        for i in range(n):\n"
    "            for j in range(n):\n"
    "                for t in range(n):\n"
    "                    c[i][j] += r[i][t] * a[t][j]\n"
    "        r = c\n"
    "    return r\n"
)


def reference(a, k):
    """A^k by recursion on k // 2 (Rule 27): a different association order."""
    n = len(a)
    if k == 0:
        return [[int(i == j) for j in range(n)] for i in range(n)]
    half = reference(a, k // 2)
    sq = [[sum(half[i][t] * half[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
    if k % 2 == 0:
        return sq
    return [[sum(sq[i][t] * a[t][j] for t in range(n)) for j in range(n)] for i in range(n)]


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
    ([], 0, []),
    ([], 3, []),
    ([[2]], 0, [[1]]),  # k = 0: the identity
    ([[2]], 10, [[1024]]),
    ([[1, 1], [1, 0]], 5, [[8, 5], [5, 3]]),  # Fibonacci F6, F5, F4
    ([[0, 1], [1, 0]], 3, [[0, 1], [1, 0]]),  # a swap, odd power
    ([[1, 1], [0, 1]], 4, [[1, 4], [0, 1]]),
    ([[-1, 0], [0, 2]], 3, [[-1, 0], [0, 8]]),
]


@pytest.mark.parametrize("a, k, want", HAND)
def test_values_by_hand(a, k, want):
    assert acl.SPECS[SPEC].oracle(a, k) == want
    assert reference(a, k) == want
    assert lib("matpow_squaring")(a, k) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([[0]], 0),
        ([[0]], 1),
        ([[True, False], [True, True]], 3),  # bools: exact ints
        ([[1, 1], [1, 0]], True),  # k == True: one multiplication
        ([[1, 2], [3, 4]], -2),  # negative k: no multiplication
        ([[0.5]], 3),  # float cells: the guarded loop
        ([[1, 2]], 0),  # not square: the guarded loop
    ],
)
def test_edge_cases_match_reference_loop(args):
    expected = acl.run_safe(lib("matpow_repeat"), acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), acl.copy_args(args)) == expected, name


def test_input_is_left_unchanged():
    a = [[1, 1], [1, 0]]
    lib("matpow_squaring")(a, 7)
    assert a == [[1, 1], [1, 0]]


# -- falsification: the decoy's minimal counterexample ----------------------
def test_decoy_fails_on_its_counterexample():
    # starts from A, not the identity: A^0 comes out as A
    assert lib("matpow_k0_decoy")([[2]], 0) == [[2]]
    assert acl.SPECS[SPEC].oracle([[2]], 0) == [[1]]


# -- adversarial: an int subclass, and seeded matrices and exponents --------
class Odd(int):
    def __mul__(self, other):
        return int(self) * int(other) + 1

    __rmul__ = __mul__


def test_adversarial_int_subclass_and_seeded_powers():
    a = [[Odd(1), 0], [0, 1]]
    assert lib("matpow_squaring")(a, 5) == lib("matpow_repeat")(a, 5)
    rng = random.Random(3)
    for _ in range(30):
        n = rng.randint(1, 4)
        a = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        k = rng.randint(0, 40)
        assert lib("matpow_squaring")(a, k) == reference(a, k)


# -- growth: k multiplications vs log k -------------------------------------
def test_growth_slow_linear_fast_log():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("matpow_repeat"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("matpow_squaring"), spec, [50, 100, 200, 400])
    assert slow.label == "~n"
    assert fast.slope < slow.slope / 2


# -- wiring: --run identifies the surface form and splices the squaring -----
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
    assert dyn["replacement"]["origin"] == "library matpow_squaring"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["power"]([[1, 1], [1, 0]], 5) == [[8, 5], [5, 3]]
