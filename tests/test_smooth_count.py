"""Tests for smooth_count: how many k in 1..L have every prime factor <= B (Euler 204)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "smooth_count"
SURFACE = {
    "hamming": (
        "def hamming(limit, bound):\n"
        "    primes = [p for p in range(2, bound + 1) if all(p % q for q in range(2, p))]\n"
        "    total = 0\n"
        "    for k in range(1, limit + 1):\n"
        "        m = k\n"
        "        for p in primes:\n"
        "            while m % p == 0:\n"
        "                m //= p\n"
        "        if m == 1:\n"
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


def reference(limit, bound):
    # independent of the oracle and of the library (Rule 27): the largest prime factor of k
    # (0 for k = 1: no prime factor) found by trial, compared with B
    count = 0
    for k in range(1, limit + 1):
        largest = max(
            [p for p in range(2, k + 1) if k % p == 0 and all(p % q for q in range(2, p))],
            default=0,
        )
        count += largest <= bound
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


@pytest.mark.parametrize(
    "limit, bound, expected", [(0, 5, 0), (1, 0, 1), (15, 3, 8), (10, 1, 1), (100, 5, 34)]
)
def test_oracle_values_by_hand(limit, bound, expected):
    # 1..15 3-smooth: 1, 2, 3, 4, 6, 8, 9, 12; Hamming numbers <= 100: 34
    assert acl.oracle_smooth_count(limit, bound) == expected


def test_oracle_matches_the_independent_reference():
    for limit in range(0, 120, 7):
        for bound in range(0, 30, 3):
            assert acl.oracle_smooth_count(limit, bound) == reference(limit, bound)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "limit, bound",
    [(-2, 3), (0, 0), (1, 0), (1, 1), (2, 2), (8, 2), (9, 2), (30, 100), (97, 96), (97, 97)],
)
def test_edge_cases_match_the_reference(limit, bound):
    for name in impls(False):
        assert acl.run_safe(lib(name), (limit, bound)) == ("ok", reference(limit, bound)), (
            name,
            limit,
            bound,
        )


@pytest.mark.parametrize("limit, bound", [(True, 2), (5, True), (5.0, 2), (None, 2)])
def test_out_of_domain_keeps_the_reference_form(limit, bound):
    slow = acl.run_safe(lib("smooth_count_divide"), (limit, bound))
    for name in impls(False):
        assert acl.run_safe(lib(name), (limit, bound)) == slow, (name, limit, bound)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 2 <= L = 2 is 2-smooth
    assert lib("smooth_count_strict_decoy")(2, 2) == 1
    assert reference(2, 2) == 2


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_204_and_bound_above_limit():
    fast = lib("smooth_count_walk")
    assert fast(10**8, 5) == 1105  # Euler 204: 5-smooth numbers <= 10^8
    assert fast(1000, 10**6) == 1000  # B > L: every k
    assert fast(1000, 1) == 1  # only 1


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "smooth_count_divide")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library smooth_count_walk"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0, 3), (1, 0), (100, 7)]:
        assert namespace["smooth_count_divide"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("smooth_count_divide"), lib("smooth_count_walk")
    t0 = time.perf_counter()
    expected = slow(*(3000, 750))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(3000, 750))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
