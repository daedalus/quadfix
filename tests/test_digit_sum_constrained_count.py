"""Tests for digit_sum_constrained_count: Euler 164's digit DP."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "digit_sum_constrained_count"
SURFACE = (
    "def count_ok(digits, bound):\n"
    "    if digits <= 0:\n"
    "        return 0\n"
    "    count = 0\n"
    "    for n in range(10 ** (digits - 1), 10 ** digits):\n"
    "        ds = str(n)\n"
    "        good = True\n"
    "        for i in range(len(ds) - 2):\n"
    "            if int(ds[i]) + int(ds[i + 1]) + int(ds[i + 2]) > bound:\n"
    "                good = False\n"
    "        if good:\n"
    "            count += 1\n"
    "    return count\n"
)
E164 = 378158756814587  # Euler 164: 20-digit numbers, no 3 digits summing past 9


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
    (1, 0, 9),  # no window exists: every one-digit number passes
    (1, 9, 9),
    (2, 0, 90),  # still no window
    (3, 0, 0),  # every window of 3 digits sums above 0 except 000, not a number
    (3, 1, 1),  # 100
    (3, 2, 4),  # 100, 101, 110, 200
    (4, 27, 9000),  # every window sum is below 28: all four-digit numbers
]


@pytest.mark.parametrize("digits, bound, want", HAND)
def test_values_by_hand(digits, bound, want):
    assert acl.SPECS[SPEC].oracle(digits, bound) == want
    for name in impls(False):
        assert lib(name)(digits, bound) == want, name


def test_euler164_answer():
    # Euler 164: 378158756814587 twenty-digit numbers have no 3 consecutive
    # digits summing past 9; only the DP reaches 20 digits
    for name in impls(False):
        if name == "dsc_dp":
            assert lib(name)(20, 9) == E164


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("digits, bound", [(0, 9), (-2, 9), (3, -1), (3, 28), (2.0, 9), (3, 9.0)])
def test_edge_cases_match_the_scan(digits, bound):
    # outside the spec: the replacement answers as the scan does
    expected = acl.run_safe(lib("dsc_scan"), (digits, bound))
    for name in impls(False):
        assert acl.run_safe(lib(name), (digits, bound)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the leading zero counted as a first digit: 10 one-digit numbers
    assert lib("dsc_leadingzero_decoy")(1, 0) == 10
    assert acl.SPECS[SPEC].oracle(1, 0) == 9
    # the final position's window skipped: every 3-digit number passes bound 0
    assert lib("dsc_lastwindow_decoy")(3, 0) == 900
    assert acl.SPECS[SPEC].oracle(3, 0) == 0


# -- adversarial: every (digits, bound) the oracle enumerates -----------------
def test_adversarial_every_small_case():
    fast = lib("dsc_dp")
    for digits in range(1, 5):
        for bound in range(0, 28):
            assert fast(digits, bound) == acl.SPECS[SPEC].oracle(digits, bound), (digits, bound)


# -- growth: the enumeration against the 90-state DP ------------------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("dsc_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("dsc_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DP -------------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library dsc_dp"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["count_ok"](3, 2) == 4
    assert ns["count_ok"](1, 0) == 9
