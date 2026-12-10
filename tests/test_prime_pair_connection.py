"""Tests for prime_pair_connection: smallest x * 10^d + p1 divisible by p2 (Euler 134)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "prime_pair_connection"
SOURCE = (
    "def connect(p1, p2):\n"
    "    x = 0\n"
    "    while int(str(x) + str(p1)) % p2 != 0:\n"
    "        x += 1\n"
    "    return int(str(x) + str(p1))\n"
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


def reference(p1, p2):
    # independent of the oracle and of the library (Rule 27): the multiples of p2 in order,
    # first one whose decimal form ends with the digits of p1
    s = p2
    while s % 10 ** len(str(p1)) != p1:
        s += p2
    return s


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
    "args, expected", [((19, 23), 1219), ((5, 7), 35), ((1, 7), 21), ((7, 1), 7), ((3, 3), 3)]
)
def test_oracle_values_by_hand(args, expected):
    # Euler 134: 1219 = 23 * 53 is the smallest number ending in 19 divisible by 23
    assert acl.oracle_prime_pair_connection(*args) == expected


def test_oracle_matches_the_independent_reference():
    for p1 in range(1, 120):
        for p2 in range(1, 120):
            if p2 % 2 and p2 % 5:
                assert acl.oracle_prime_pair_connection(p1, p2) == reference(p1, p2), (p1, p2)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("args", [(1, 1), (9, 1), (10, 3), (100, 7), (99, 99), (3, 9999)])
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


@pytest.mark.parametrize("args", [(0, 7), (True, 7), (3, True), (3.0, 7), (3, 7.0), (None, 7)])
def test_out_of_domain_keeps_the_reference_form(args):
    slow = acl.run_safe(lib("prime_pair_connection_walk"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


def test_wide_values_are_exact():
    # the largest pair of Euler 134: 999983 and the next prime 1000003
    got = lib("prime_pair_connection_inverse")(999983, 1000003)
    assert got % 1000003 == 0 and got % 10**6 == 999983
    assert got == reference(999983, 1000003)


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # 10^0 instead of 10^1 in the inverse: x = 6, and 61 is no multiple of 7
    assert lib("prime_pair_connection_short_power_decoy")(1, 7) == 61
    assert reference(1, 7) == 21


# -- adversarial: digit-count boundaries of p1 --------------------------------
@pytest.mark.parametrize("p1", [9, 10, 99, 100, 999, 1000])
def test_adversarial_digit_boundaries(p1):
    fast = lib("prime_pair_connection_inverse")
    for p2 in (3, 7, 11, 13, 101, 997):
        assert fast(p1, p2) == reference(p1, p2), (p1, p2)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library prime_pair_connection_inverse"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in ((19, 23), (1, 7), (5, 7)):
        assert namespace["connect"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("prime_pair_connection_walk"), lib("prime_pair_connection_inverse")
    args = (1, 100_009)
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
