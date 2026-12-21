"""Tests for pell_min_x: a y-scan against the convergents of sqrt(D)."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl

SPEC = "pell_min_x"
SURFACE = (
    "def smallest_x(d):\n"
    "    from math import isqrt\n"
    "    y = 1\n"
    "    while True:\n"
    "        t = d * y * y + 1\n"
    "        x = isqrt(t)\n"
    "        if x * x == t:\n"
    "            return x\n"
    "        y += 1\n"
)

# Euler 66: D = 661 maximizes the fundamental solution below 1000
E66_X_661 = 16421658242965910275055840472270471049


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
    (2, 3),  # 3^2 - 2*1^2 = 1
    (3, 2),  # 2^2 - 3*1^2 = 1
    (5, 9),  # 9^2 - 5*4^2 = 1
    (7, 8),  # 8^2 - 7*3^2 = 1, Euler 66's example
    (13, 649),  # 649^2 - 13*180^2 = 1
]


@pytest.mark.parametrize("d, want", HAND)
def test_values_by_hand(d, want):
    # re-derived: want^2 - d*y^2 = 1 for the least such y
    y = round(math.sqrt((want * want - 1) / d))
    assert want * want - d * y * y == 1
    assert acl.SPECS[SPEC].oracle(d) == want
    for name in impls(False):
        assert lib(name)(d) == want, name


def test_euler66_answer():
    # Euler 66: D = 661 has the largest fundamental solution below 1000; only
    # the convergent side reaches it
    for name in impls(False):
        if name != "pell_convergents":
            continue
        assert lib(name)(661) == E66_X_661
    assert lib("pell_convergents")(661) == E66_X_661


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("d", [-4, 2.0, 3.0, 2.5])
def test_edge_cases_match_the_scan(d):
    # outside the spec: the replacement answers as the scan does (a square D
    # hangs in both, so it stays out; floats raise at isqrt)
    expected = acl.run_safe(lib("pell_scan"), (d,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (d,)) == expected, name


def test_non_int_raises_like_the_scan():
    for name in impls(False):
        assert acl.run_safe(lib(name), (2.5,)) == acl.run_safe(lib("pell_scan"), (2.5,))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the convergent at period - 1 taken unchecked: an odd period returns the
    # -1 solution (2 gives 1, not 3)
    assert lib("pell_even_decoy")(2) == 1
    assert acl.SPECS[SPEC].oracle(2) == 3
    # one term past the period: 3 gives 5, not 2
    assert lib("pell_extra_decoy")(3) == 5
    assert acl.SPECS[SPEC].oracle(3) == 2


# -- adversarial: the n^2 + 1 family against the oracle's y-scan ------------
def test_adversarial_the_family_formula():
    # D = n^2 + 1 has the fundamental solution (x, y) = (2n^2 + 1, 2n): the
    # oracle's scan reaches every y, so the check is independent of the
    # convergents
    fast = lib("pell_convergents")
    for n in range(1, 101):
        assert acl.SPECS[SPEC].oracle(n * n + 1) == 2 * n * n + 1, n
        assert fast(n * n + 1) == 2 * n * n + 1, n


def test_adversarial_every_non_square_below_60():
    fast = lib("pell_convergents")
    for d in range(2, 61):
        if math.isqrt(d) ** 2 == d:
            continue
        x = fast(d)
        y = math.isqrt((x * x - 1) // d)
        assert x * x - d * y * y == 1, d
        assert x == acl.SPECS[SPEC].oracle(d), d


# -- growth: the y-scan against the convergent walk ------------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("pell_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("pell_convergents"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the convergents ---
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library pell_convergents"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["smallest_x"](2) == 3
    assert ns["smallest_x"](7) == 8
