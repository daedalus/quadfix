"""Tests for next_poly_terms: one difference table instead of a Lagrange fit per prefix."""

from __future__ import annotations

import argparse
import math
import random

import pytest

import quadfix.acl as acl

SPEC = "next_poly_terms"
SURFACE = (
    "def next_terms(ys):\n"
    "    from fractions import Fraction\n"
    "    out = []\n"
    "    for k in range(1, len(ys) + 1):\n"
    "        v = Fraction(0)\n"
    "        for i in range(1, k + 1):\n"
    "            term = Fraction(ys[i - 1])\n"
    "            for j in range(1, k + 1):\n"
    "                if j != i:\n"
    "                    term *= Fraction(k + 1 - j, i - j)\n"
    "            v += term\n"
    "        out.append(int(v))\n"
    "    return out\n"
)


def reference(ys):
    """P_k(k + 1) = sum over i < k of (-1)^(k-1-i) C(k, i) ys[i] (Rule 27: no fit)."""
    return [
        sum((-1) ** (k - 1 - i) * math.comb(k, i) * ys[i] for i in range(k))
        for k in range(1, len(ys) + 1)
    ]


def euler101(n):
    return sum((-n) ** e for e in range(11))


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
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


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
    ([7], [7]),
    ([3, 3, 3], [3, 3, 3]),
    ([0, 1], [0, 2]),
    ([1, 8, 27, 64], [1, 15, 58, 125]),  # Euler 101's n^3 example
]


@pytest.mark.parametrize("ys, want", HAND)
def test_values_by_hand(ys, want):
    assert reference(ys) == want
    assert acl.SPECS[SPEC].oracle(ys) == want
    for name in impls(False):
        assert lib(name)(list(ys)) == want, name


def test_euler101_fits_sum():
    # the first incorrect terms of u(n) = 1 - n + n^2 - ... + n^10 sum to 37076114526
    ys = [euler101(n) for n in range(1, 12)]
    assert sum(reference(ys)[:10]) == 37076114526
    for name in impls(False):
        assert sum(lib(name)(ys)[:10]) == 37076114526, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "ys",
    [[-5], [True, False, True], [0, 0, 0, 0], [-3, 7, -11, 2], [2.5, 1.0], [10**30, -(10**30)]],
)
def test_edge_cases_match_the_lagrange_fit(ys):
    # bool and float items are outside the spec: the replacement answers as the fit does
    expected = acl.run_safe(lib("npt_lagrange"), (list(ys),))
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(ys),)) == expected, name


def test_input_is_not_mutated():
    ys = [1, 8, 27, 64]
    for name in impls(False):
        lib(name)(ys)
        assert ys == [1, 8, 27, 64], name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # float division rounds 2 * (2^53 + 1) to 2^54
    big = [0, 2**53 + 1]
    assert reference(big) == [0, 2**54 + 2]
    assert lib("npt_float_decoy")(big) != reference(big)
    # the top difference dropped: [0, 1] fits degree 0, not 1
    assert lib("npt_lowdegree_decoy")([0, 1]) == [0, 1]


# -- adversarial: every list up to length 5 over a mixed alphabet, big values -
def test_adversarial_every_short_list():
    fast = lib("npt_differences")
    alphabet = (-2, 0, 1, 5)
    for n in range(6):
        for idx in range(len(alphabet) ** n):
            ys = [alphabet[idx // len(alphabet) ** p % len(alphabet)] for p in range(n)]
            assert fast(ys) == reference(ys), ys


def test_adversarial_random_big_values():
    rng = random.Random(101)
    fast = lib("npt_differences")
    for _ in range(40):
        ys = [rng.randint(-(10**20), 10**20) for _ in range(rng.randint(0, 25))]
        assert fast(ys) == reference(ys), ys


# -- growth: a fit per prefix against one difference table ------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("npt_lagrange"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("npt_differences"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the difference table
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library npt_differences"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["next_terms"]([1, 8, 27, 64]) == [1, 15, 58, 125]
