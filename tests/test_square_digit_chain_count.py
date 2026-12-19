"""Tests for square_digit_chain_count: a digit DP over the square sums instead of every chain."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "square_digit_chain_count"
SURFACE = (
    "def count_89(limit):\n"
    "    count = 0\n"
    "    for n in range(1, limit):\n"
    "        x = n\n"
    "        while x != 1 and x != 89:\n"
    "            x = sum(int(c) ** 2 for c in str(x))\n"
    "        if x == 89:\n"
    "            count += 1\n"
    "    return count\n"
)


def terminal(n):
    """Follow the chain, remembering every value, until one repeats (Rule 27)."""
    seen = []
    while n not in seen:
        seen.append(n)
        n = sum(int(c) ** 2 for c in str(n))
    return 89 if 89 in seen else 1


def reference(limit):
    return sum(terminal(n) == 89 for n in range(1, limit))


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
        time_sizes=[1000, 2000, 4000],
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
    (2, 0),  # 1 stays at 1
    (3, 1),  # 2 4 16 37 58 89
    (8, 5),  # 2, 3, 4, 5, 6; 7 -> 49 -> 97 -> 130 -> 10 -> 1
    (10, 7),  # and 8, 9
    (90, 73),
]


@pytest.mark.parametrize("limit, want", HAND)
def test_values_by_hand(limit, want):
    assert acl.SPECS[SPEC].oracle(limit) == want
    assert reference(limit) == want
    for name in impls(False):
        assert lib(name)(limit) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("limit", [-7, 0, 1, 2, True, False, 99, 100, 101, 1000])
def test_edge_cases_match_oracle(limit):
    expected = acl.SPECS[SPEC].oracle(limit)
    for name in impls(False):
        assert acl.run_safe(lib(name), (limit,)) == ("ok", expected), name


def test_non_int_raises_like_the_reference():
    for name in impls(False):
        assert acl.run_safe(lib(name), (10.0,)) == acl.run_safe(lib("sdc_scan"), (10.0,)), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # stop at the first repeat and test that value: 2's chain repeats at 4, not 89
    assert reference(3) == 1
    assert lib("sdc_firstrepeat_decoy")(3) == 0
    # the DP counts up to the limit itself: 2 and 3 both reach 89
    assert lib("sdc_inclusive_decoy")(3) == 2


# -- adversarial: every limit up to 1200, powers of ten and their neighbours -
def test_adversarial_every_small_limit():
    for limit in range(1200):
        assert lib("sdc_digit_dp")(limit) == reference(limit), limit


@pytest.mark.parametrize("limit", [10**4, 10**4 + 1, 10**4 - 1, 54321])
def test_adversarial_digit_boundaries(limit):
    assert lib("sdc_digit_dp")(limit) == lib("sdc_scan")(limit)


def test_euler_92_scale_without_the_scan():
    # Euler 92's answer below ten million, by the DP alone (the scan would take minutes)
    assert lib("sdc_digit_dp")(10**7) == 8581146


# -- growth: one chain per start against a DP over the digits --------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("sdc_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("sdc_digit_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the DP -------------
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library sdc_digit_dp"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["count_89"](10) == 7
