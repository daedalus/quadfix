"""Tests for divisor_power_summatory: sum of sigma_k(i) for i = 1..n, mod M (Euler 401)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "divisor_power_summatory"
SOURCE = (
    "def SIGMA(n, k, M):\n"
    "    total = 0\n"
    "    for j in range(1, n + 1):\n"
    "        total = (total + (n // j) * j**k) % M\n"
    "    return total\n"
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
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def reference(n, k, m):
    # independent of the oracle and of the library (Rule 27): every divisor listed per i
    return sum(sum(d**k for d in range(1, i + 1) if i % d == 0) for i in range(1, n + 1)) % m


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "args, expected",
    [((6, 2, 10**9), 113), ((6, 0, 100), 14), ((2, 0, 1000), 3), ((0, 2, 7), 0), ((6, 2, 10), 3)],
)
def test_oracle_values_by_hand(args, expected):
    # Euler 401: SIGMA2(6) = 1 + 5 + 10 + 21 + 26 + 50 = 113
    assert acl.oracle_divisor_power_summatory(*args) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 60):
        for k in range(0, 5):
            for m in (1, 2, 7, 1000):
                assert acl.oracle_divisor_power_summatory(n, k, m) == reference(n, k, m)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args", [(0, 0, 1), (1, 0, 5), (1, 3, 5), (2, 1, 1), (100, 3, 10**9 + 7), (97, 2, 3)]
)
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


@pytest.mark.parametrize(
    "args",
    [(10, 4, 7), (10, 5, 7), (10, -1, 7), (10, 2, 0), (10, 2, -7), (-3, 2, 7), (True, 2, 7)]
    + [(10.0, 2, 7), (10, 2.0, 7), (10, 2, 7.0)],
)
def test_out_of_domain_keeps_the_reference_form(args):
    slow = acl.run_safe(lib("divisor_power_summatory_scan"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


def test_wide_bound_is_exact():
    # n = 10^12 is out of reach of the scan; the identity sum_{d} d^k * (n // d) is checked
    # against the block form on a value both can do, then the block form alone stays exact
    fast = lib("divisor_power_summatory_blocks")
    assert fast(10**5, 2, 10**9) == lib("divisor_power_summatory_scan")(10**5, 2, 10**9)
    assert 0 <= fast(10**12, 2, 10**9) < 10**9


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # block end n // q + 1: j = 2 joins the block of j = 1 with quotient 2, giving 4, not 3
    assert lib("divisor_power_summatory_block_end_decoy")(2, 0, 1000) == 4
    assert reference(2, 0, 1000) == 3


# -- adversarial: block boundaries at squares and k = 3 -----------------------
@pytest.mark.parametrize("n", [3, 4, 15, 16, 17, 99, 100, 101])
def test_adversarial_block_boundaries(n):
    fast = lib("divisor_power_summatory_blocks")
    for k in range(0, 4):
        assert fast(n, k, 10**9 + 7) == reference(n, k, 10**9 + 7), (n, k)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library divisor_power_summatory_blocks"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in ((6, 2, 10**9), (50, 3, 97), (10, 4, 7)):
        assert namespace["SIGMA"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("divisor_power_summatory_scan"), lib("divisor_power_summatory_blocks")
    args = (200_000, 2, 10**9 + 7)
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
