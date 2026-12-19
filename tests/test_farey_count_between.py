"""Tests for farey_count_between: a Moebius sum of closed-form counts instead of every fraction."""

from __future__ import annotations

import argparse
import math
from fractions import Fraction

import pytest

import quadfix.acl as acl

SPEC = "farey_count_between"
SURFACE = (
    "def count_fractions(limit):\n"
    "    from math import gcd\n"
    "    count = 0\n"
    "    for d in range(1, limit + 1):\n"
    "        for n in range(d // 3 + 1, (d - 1) // 2 + 1):\n"
    "            if gcd(n, d) == 1:\n"
    "                count += 1\n"
    "    return count\n"
)


def reference(limit):
    """Every distinct Fraction strictly between 1/3 and 1/2 (Rule 27: no gcd loop)."""
    low, high = Fraction(1, 3), Fraction(1, 2)
    return len(
        {
            Fraction(a, b)
            for b in range(1, limit + 1)
            for a in range(b)
            if low < Fraction(a, b) < high
        }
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
    (0, 0),
    (2, 0),  # 1/2 itself is excluded
    (5, 1),  # 2/5
    (8, 3),  # Euler 73: 3/8, 2/5, 3/7
    (10, 4),  # 4/10 is 2/5 again; 4/9 is new
]


@pytest.mark.parametrize("limit, want", HAND)
def test_values_by_hand(limit, want):
    assert reference(limit) == want
    assert acl.SPECS[SPEC].oracle(limit) == want
    for name in impls(False):
        assert lib(name)(limit) == want, name


def test_euler73_answer():
    # Euler 73: 7295372 fractions for denominators up to 12000
    for name in impls(False):
        if name != "farey_scan":
            assert lib(name)(12000) == 7295372, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("limit", [-5, -1, 0, 1, True, False, 3, 6, 7])
def test_edge_cases_match_the_scan(limit):
    # bool is outside the spec: the replacement answers as the scan does
    expected = acl.run_safe(lib("farey_scan"), (limit,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (limit,)) == expected, name


def test_non_int_raises_like_the_reference():
    for name in impls(False):
        assert acl.run_safe(lib(name), (8.0,)) == acl.run_safe(lib("farey_scan"), (8.0,))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the endpoints counted: 1/2 at 2
    assert lib("farey_endpoints_decoy")(2) == 1
    # no reduction: 4/10 counted beside 2/5
    assert lib("farey_unreduced_decoy")(10) == 5


# -- adversarial: every limit up to 400 against the gcd loop --------------
def test_adversarial_every_small_limit():
    fast = lib("farey_mobius")
    count = 0
    for b in range(1, 401):
        count += sum(math.gcd(a, b) == 1 for a in range(b // 3 + 1, (b - 1) // 2 + 1))
        assert fast(b) == count, b


# -- growth: every fraction against one sieve -------------------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("farey_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("farey_mobius"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the Moebius sum ---
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library farey_mobius"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["count_fractions"](8) == 3
