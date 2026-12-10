"""Tests for eight_divisor_count: how many k <= N have exactly eight divisors (Euler 501)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "eight_divisor_count"
SURFACE = {
    "divisor_list": (
        "def f(n):\n"
        "    total = 0\n"
        "    for k in range(1, n + 1):\n"
        "        divs = [d for d in range(1, k + 1) if k % d == 0]\n"
        "        if len(divs) == 8:\n"
        "            total += 1\n"
        "    return total\n"
    ),
}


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


def reference(n):
    # independent of the oracle and of the library (Rule 27): tau from the prime exponents,
    # tau = prod(e + 1), exponents by repeated division
    count = 0
    for k in range(1, n + 1):
        tau, m, p = 1, k, 2
        while m > 1:
            e = 0
            while m % p == 0:
                m, e = m // p, e + 1
            tau *= e + 1
            p += 1
        count += tau == 8
    return count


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


@pytest.mark.parametrize("n, expected", [(-1, 0), (0, 0), (23, 0), (24, 1), (30, 2), (100, 10)])
def test_oracle_values_by_hand(n, expected):
    # Euler 501: 24, 30, 40, 42, 54, 56, 66, 70, 78 and 88 below 100
    assert acl.oracle_eight_divisor_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 400, 3):
        assert acl.oracle_eight_divisor_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 16, 23, 24, 127, 128, 129])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("eight_divisor_count_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 16 = 2^4 has the five divisors 1, 2, 4, 8, 16
    assert lib("eight_divisor_count_fourth_power_decoy")(16) == 1
    assert reference(16) == 0
    assert lib("eight_divisor_count_fourth_power_decoy")(15) == reference(15)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_501_and_shape_boundaries():
    fast = lib("eight_divisor_count_lucy")
    assert (fast(1000), fast(10**6)) == (180, 224427)  # Euler 501
    # 128 = 2^7, 135 = 3^3 * 5, 105 = 3 * 5 * 7: each shape at its boundary
    for n in (104, 105, 127, 128, 134, 135, 3000):
        assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "eight_divisor_count_scan")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library eight_divisor_count_lucy"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (24,), (200,)]:
        assert namespace["eight_divisor_count_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("eight_divisor_count_scan"), lib("eight_divisor_count_lucy")
    t0 = time.perf_counter()
    expected = slow(*(2000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(2000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
