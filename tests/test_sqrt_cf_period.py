"""Tests for sqrt_cf_period: a float expansion against the exact recurrence."""

from __future__ import annotations

import argparse
import math

import pytest

import quadfix.acl as acl

SPEC = "sqrt_cf_period"
SURFACE = (
    "def cf_period(n):\n"
    "    from decimal import Decimal, localcontext\n"
    "    from math import isqrt\n"
    "    a0 = isqrt(n)\n"
    "    if a0 * a0 == n:\n"
    "        return 0\n"
    "    count = 16\n"
    "    while True:\n"
    "        with localcontext() as ctx:\n"
    "            ctx.prec = 4 * count + 40\n"
    "            x = Decimal(n).sqrt() - a0\n"
    "            terms = []\n"
    "            for _ in range(count):\n"
    "                a = int(1 / x)\n"
    "                terms.append(a)\n"
    "                x = 1 / x - a\n"
    "        for i in range(1, count // 2 + 1):\n"
    "            blocks = count // i\n"
    "            if all(terms[j * i : (j + 1) * i] == terms[:i] for j in range(1, blocks)):\n"
    "                return i\n"
    "        count += 16\n"
)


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
    (0, 0),  # a perfect square terminates at once
    (1, 0),
    (4, 0),
    (2, 1),  # sqrt(2) = [1; overline{2}]
    (3, 2),  # sqrt(3) = [1; overline{1, 2}]
    (7, 4),  # sqrt(7) = [2; overline{1, 1, 1, 4}]
    (23, 4),  # sqrt(23) = [4; overline{1, 3, 1, 8}], Euler 64's example
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    # the hand values are re-derived from the published expansions, not the code
    assert acl.SPECS[SPEC].oracle(n) == want
    for name in impls(False):
        assert lib(name)(n) == want, name


def test_euler64_count():
    # Euler 64: 1322 of the n below 10000 have an odd period; the fast side
    # reaches the whole range, the float side only its verified window
    odd = sum(
        1
        for n in range(2, 10001)
        if math.isqrt(n) ** 2 != n and lib("scf_recur")(n) % 2 == 1
    )
    assert odd == 1322


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, True, False, 4, 2.0])
def test_edge_cases_match_the_float_expansion(n):
    # bools and floats are outside the spec: the replacement answers as the
    # float expansion does
    expected = acl.run_safe(lib("scf_float"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # plain floats: the 2 a0 of a long period is missed, the walk runs on
    assert lib("scf_float64_decoy")(139) == 393
    assert acl.SPECS[SPEC].oracle(139) == 18
    # only the first half of the blocks: the nine 1s of sqrt(819) read as period 1
    assert lib("scf_halfwindow_decoy")(819) == 1
    assert acl.SPECS[SPEC].oracle(819) == 10


# -- adversarial: the float expansion against the recurrence -----------------
def test_adversarial_the_verified_window_is_exact():
    fast = lib("scf_recur")
    for n in range(2, 2101):
        if math.isqrt(n) ** 2 == n:
            continue
        assert lib("scf_float")(n) == fast(n), n


# -- growth: the float expansion against one small-int step per term ---------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("scf_float"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("scf_recur"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the recurrence -----
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library scf_recur"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["cf_period"](2) == 1
    assert ns["cf_period"](23) == 4
