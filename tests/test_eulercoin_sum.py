"""Tests for eulercoin_sum: sum of the new minima of k * inc mod m, gcd(inc, m) == 1 (Euler 700)."""

from __future__ import annotations

import argparse
import itertools
import math
import time

import pytest

import quadfix.acl as acl

SPEC = "eulercoin_sum"
SOURCE = (
    "def coins(inc, mod):\n"
    "    best = mod\n"
    "    total = 0\n"
    "    k = 1\n"
    "    while best > 1:\n"
    "        v = k * inc % mod\n"
    "        if v < best:\n"
    "            best = v\n"
    "            total += v\n"
    "        k += 1\n"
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


def reference(inc, mod):
    # independent of the oracle and of the library (Rule 27): the distinct running minima
    terms = [k * inc % mod for k in range(1, mod)]
    return sum(set(itertools.accumulate(terms, min)))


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
    [((2, 5), 3), ((3, 7), 6), ((1, 9), 1), ((6, 7), 21), ((9, 4), 1)],
)
def test_oracle_values_by_hand(args, expected):
    # (2, 5): 2, 4, 1, 3 -> coins 2, 1; (3, 7): 3, 6, 2, 5, 1, 4 -> 3, 2, 1;
    # (6, 7): 6, 5, 4, 3, 2, 1 all coins; (9, 4): 9 mod 4 = 1 first
    assert acl.oracle_eulercoin_sum(*args) == expected


def test_oracle_matches_the_independent_reference():
    for mod in range(2, 60):
        for inc in range(-mod, 2 * mod):
            if math.gcd(inc, mod) == 1:
                assert acl.oracle_eulercoin_sum(inc, mod) == reference(inc, mod), (inc, mod)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("args", [(1, 2), (3, 2), (-1, 2), (-1, 7), (1, 1000), (999, 1000)])
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


@pytest.mark.parametrize(
    "args", [(2, 4), (0, 5), (3, 1), (3, 0), (3, -7), (True, 5), (2.0, 5), (2, 5.0), (None, 5)]
)
def test_out_of_domain_keeps_the_reference_form(args):
    slow = acl.run_safe(lib("eulercoin_sum_walk"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


def test_euler_700_answer():
    # beyond any walk: 4503599627370517 terms
    assert lib("eulercoin_sum_euclid")(1504170715041707, 4503599627370517) == 1517926517777556


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # (2, 5): 2 + 2 = 4 < 5 is a new maximum, not a coin; the decoy stops there and misses 1
    assert lib("eulercoin_sum_first_run_decoy")(2, 5) == 2
    assert reference(2, 5) == 3


# -- adversarial: one long run of coins, and alternating runs -----------------
@pytest.mark.parametrize("mod", [97, 1009, 4099])
def test_adversarial_long_runs(mod):
    fast = lib("eulercoin_sum_euclid")
    for inc in (mod - 1, mod - 2, 2, (mod + 1) // 2, mod // 3 + 1):
        if math.gcd(inc, mod) == 1:
            assert fast(inc, mod) == reference(inc, mod), (inc, mod)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library eulercoin_sum_euclid"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in ((2, 5), (6, 7), (999, 1000)):
        assert namespace["coins"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("eulercoin_sum_walk"), lib("eulercoin_sum_euclid")
    args = (12345, 100_003)
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
