"""Tests for range_lcm_sum: lcm(s1, ..., s2) summed over 1 <= s1 <= s2 <= N (Euler 858)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "range_lcm_sum"
SURFACE = {
    "reduce_slices": (
        "from functools import reduce\n"
        "from math import lcm\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    s = 0\n"
        "    for a in range(1, n + 1):\n"
        "        for b in range(a, n + 1):\n"
        "            s += reduce(lcm, range(a, b + 1))\n"
        "    return s\n"
    ),
    "lambda_lcm": (
        "from functools import reduce\n"
        "from math import gcd\n"
        "\n"
        "g = lambda xs: reduce(lambda x, y: x * y // gcd(x, y), xs, 1)\n"
        "\n"
        "\n"
        "def f(n):\n"
        "    return sum(g(range(a, b + 1)) for a in range(1, n + 1) for b in range(a, n + 1))\n"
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
    # independent of the oracle and of the library (Rule 27): the lcm of a run is the
    # product of the largest prime power <= s2 of each prime with a multiple in the run
    total = 0
    for s1 in range(1, n + 1):
        for s2 in range(s1, n + 1):
            value = 1
            for p in range(2, s2 + 1):
                if all(p % q for q in range(2, p)):
                    best = 1
                    for k in range(s1, s2 + 1):
                        e, m = 1, k
                        while m % p == 0:
                            m //= p
                            e *= p
                        best = max(best, e)
                    value *= best
            total += value
    return total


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
    "n, expected", [(-1, 0), (0, 0), (1, 1), (2, 5), (3, 20), (4, 60), (5, 265)]
)
def test_oracle_values_by_hand(n, expected):
    # 4: the runs from 1 give 1, 2, 6, 12; from 2: 2, 6, 12; from 3: 3, 12; from 4: 4
    assert acl.oracle_range_lcm_sum(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 25, 2):
        assert acl.oracle_range_lcm_sum(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 8, 9])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("range_lcm_sum_runs"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 2..4 shares the factor 2 between 2 and 4: lcm 12, product 24
    assert lib("range_lcm_sum_product_decoy")(4) == 84
    assert reference(4) == 60
    assert lib("range_lcm_sum_product_decoy")(3) == reference(3)


# -- adversarial -------------------------------------------------------------


def test_adversarial_big_lcms():
    fast = lib("range_lcm_sum_running")
    for n in (15, 16, 27, 30):
        assert fast(n) == reference(n), n
    # the runs ending at 20 include 1..20, whose lcm alone is 232792560
    assert fast(20) - fast(19) > 232792560


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "range_lcm_sum_runs")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library range_lcm_sum_running"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (4,), (40,)]:
        assert namespace["range_lcm_sum_runs"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("range_lcm_sum_runs"), lib("range_lcm_sum_running")
    t0 = time.perf_counter()
    expected = slow(*(150,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(150,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
