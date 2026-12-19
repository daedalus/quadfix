"""Tests for digit_count_upto: a count per digit position instead of every number."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "digit_count_upto"
SURFACE = (
    "def count_digit(n, d):\n"
    "    total = 0\n"
    "    for k in range(1, n + 1):\n"
    "        total += str(k).count(str(d))\n"
    "    return total\n"
)


def digits_of(k):
    """k's decimal digits by divmod (Rule 27: no str)."""
    out = []
    while k:
        k, r = divmod(k, 10)
        out.append(r)
    return out


def reference(n, d):
    return sum(digits_of(k).count(d) for k in range(1, n + 1))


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
    (0, 1, 0),
    (1, 0, 0),  # no leading zeros
    (9, 9, 1),
    (10, 0, 1),
    (13, 1, 6),  # Euler 156: 1, 10, 11, 11, 12, 13
    (100, 0, 11),  # 10, 20, ..., 90, and 100's two
    (199981, 1, 199981),  # Euler 156: a fixed point of f(n, 1)
]


@pytest.mark.parametrize("n, d, want", HAND)
def test_values_by_hand(n, d, want):
    assert reference(n, d) == want
    assert acl.SPECS[SPEC].oracle(n, d) == want
    for name in impls(False):
        assert lib(name)(n, d) == want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "n, d",
    [(-5, 1), (0, 0), (1, 1), (True, 1), (10, True), (55, False), (99, 9), (1000, 0), (12, 12)],
)
def test_edge_cases_match_the_scan(n, d):
    # bool and two-digit d are outside the spec: the replacement answers as the scan does
    expected = acl.run_safe(lib("dcu_scan"), (n, d))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n, d)) == expected, name


def test_non_int_raises_like_the_reference():
    for name in impls(False):
        assert acl.run_safe(lib(name), (10.0, 1)) == acl.run_safe(lib("dcu_scan"), (10.0, 1))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # 0 counted like any digit: the units position of 1 is taken for a leading zero
    assert reference(1, 0) == 0
    assert lib("dcu_leadingzero_decoy")(1, 0) == 1
    # 1..n - 1: n itself is left out
    assert lib("dcu_exclusive_decoy")(1, 1) == 0


# -- adversarial: every n up to 1500 for every digit, powers of ten --------
def test_adversarial_every_small_n_and_digit():
    fast = lib("dcu_positions")
    for d in range(10):
        running = 0
        for n in range(1, 1500):
            running += digits_of(n).count(d)
            assert fast(n, d) == running, (n, d)


@pytest.mark.parametrize("n", [10**6 - 1, 10**6, 10**6 + 1, 1234567])
def test_adversarial_digit_boundaries(n):
    for d in (0, 1, 9):
        assert lib("dcu_positions")(n, d) == reference(n, d), (n, d)


# -- growth: str per number against one step per digit position ------------
def test_growth_slow_costs_more_and_grows_faster():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("dcu_scan"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("dcu_positions"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope


# -- wiring: --run identifies the surface form and ranks the position count -
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library dcu_positions"
    ns: dict = {}
    exec(compile(out.read_text(), "fast", "exec"), ns)  # noqa: S102
    assert ns["count_digit"](13, 1) == 6
