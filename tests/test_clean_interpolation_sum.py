"""Tests for clean_interpolation_sum: p(x) mod P recovered from the sum of p(w^j * tau + x)."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "clean_interpolation_sum"
SOURCE_DIRECT = (
    "def value_at(c, x, tau, p):\n"
    "    total = 0\n"
    "    for k in range(len(c)):\n"
    "        total = (total + c[k] * pow(x, k, p)) % p\n"
    "    return total\n"
)
SOURCE_ROOTS = (
    "def value_at(c, x, tau, p):\n"
    "    root = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(1, p)}) == p - 1)\n"
    "    total = 0\n"
    "    power = 1\n"
    "    for _ in range(p - 1):\n"
    "        power = power * root % p\n"
    "        y = (power * tau + x) % p\n"
    "        value = 0\n"
    "        for coeff in reversed(c):\n"
    "            value = (value * y + coeff) % p\n"
    "        total = (total - value) % p\n"
    "    return total\n"
)
SURFACE = {"roots": SOURCE_ROOTS}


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
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def horner(coeffs, x, p):
    # independent of the oracle's power sum
    value = 0
    for c in reversed(coeffs):
        value = (value * x + c) % p
    return value


def primitive_root(p):
    # independent of the library: smallest g whose powers hit every unit
    return next(g for g in range(2, p) if {pow(g, k, p) for k in range(p - 1)} == set(range(1, p)))


# -- control first: the oracle against itself must pass (Rule 19) -------------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) -----------------------------
@pytest.mark.parametrize(
    "coeffs, x, p, expected",
    [
        ([], 3, 5, 0),  # the zero polynomial
        ([4], 2, 5, 4),  # constant
        ([1, 1], 2, 5, 3),  # 1 + x
        ([3, 2, 1], 4, 7, 6),  # 3 + 8 + 16 = 27 mod 7
        ([0, 0, 1], 3, 5, 4),  # x^2 = 9 mod 5
    ],
)
def test_oracle_values_by_hand(coeffs, x, p, expected):
    assert acl.oracle_clean_interpolation_sum(coeffs, x, 0, p) == expected


# -- the identity itself, derived without the library (Rule 27) ------------------
@pytest.mark.parametrize("p", [3, 5, 7, 11, 13])
def test_negated_root_sum_recovers_the_value_for_every_tau(p):
    rng = random.Random(p)
    root = primitive_root(p)
    coeffs = [rng.randrange(p) for _ in range(p - 1)]  # degree p - 2 < p - 1
    for x in range(p):
        for tau in range(p):
            total = -sum(horner(coeffs, pow(root, j, p) * tau + x, p) for j in range(1, p)) % p
            assert total == horner(coeffs, x, p), (p, x, tau)


def test_degree_p_minus_one_breaks_the_identity():
    # x^(P-1) has degree P - 1, not below P - 1: the sum no longer cancels tau
    p, root = 5, 2
    coeffs = [0, 0, 0, 0, 1]
    x = 2
    got = [
        -sum(horner(coeffs, pow(root, j, p) * tau + x, p) for j in range(1, p)) % p
        for tau in range(p)
    ]
    assert len(set(got)) > 1 or got[0] != horner(coeffs, x, p)


# -- edge cases (Rule 29): empty, constant, zero x and tau, smallest prime ------
@pytest.mark.parametrize("name", ["clean_interp_roots", "clean_interp_horner"])
def test_edge_cases(name):
    fn = lib(name)
    assert acl.run_safe(fn, ([], 1, 1, 3)) == ("ok", 0)
    assert acl.run_safe(fn, ([2], 0, 0, 3)) == ("ok", 2)
    assert acl.run_safe(fn, ([1, 1], 0, 2, 3)) == ("ok", 1)  # x = 0: constant term
    assert acl.run_safe(fn, ([1, 2], 2, 2, 3)) == ("ok", 2)  # 1 + 4 = 5 mod 3
    assert acl.run_safe(fn, ([5, 5, 5], 7, 7, 101)) == ("ok", 5 * (1 + 7 + 49) % 101)


# -- falsification: each decoy is kept for a reason ----------------------------
def test_decoys_fail_on_their_counterexamples():
    assert acl.oracle_clean_interpolation_sum([1], 0, 0, 3) == 1
    assert lib("clean_interp_nosign_decoy")([1], 0, 0, 3) == 2  # sum is -1 without the sign
    assert lib("clean_interp_short_decoy")([1], 0, 0, 3) == 2  # one term of two


# -- adversarial: tau never reaches the answer, even with the root at its edge --
def test_tau_does_not_change_any_implementation():
    coeffs = [4, 0, 9, 3, 1]
    for name in impls(False):
        results = {lib(name)(coeffs, 6, tau, 11) for tau in range(11)}
        assert results == {horner(coeffs, 6, 11)}, name


# -- wiring: --run identifies the root-sum form and rewrites it ----------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "value_at")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_root_sum_to_horner(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_ROOTS, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library clean_interp_horner"
    namespace = namespace_of(out.read_text())
    assert namespace["value_at"]([3, 2, 1], 4, 9, 7) == 6


# -- growth: P - 1 evaluations is quadratic in the degree, one pass linear -------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("clean_interp_roots"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("clean_interp_horner"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
