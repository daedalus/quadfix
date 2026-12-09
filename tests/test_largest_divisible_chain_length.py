"""Tests for largest_divisible_chain_length: longest divisibility chain."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "largest_divisible_chain_length"
SOURCE_ENUM = (
    "def longest(a):\n"
    "    b = sorted(a)\n"
    "    best = 0\n"
    "    def rec(start, last, length):\n"
    "        nonlocal best\n"
    "        best = max(best, length)\n"
    "        for j in range(start, len(b)):\n"
    "            if b[j] % last == 0:\n"
    "                rec(j + 1, b[j], length + 1)\n"
    "    rec(0, 1, 0)\n"
    "    return best\n"
)
SOURCE_DP = (
    "def longest(a):\n"
    "    b = sorted(a)\n"
    "    dp = [1] * len(b)\n"
    "    for i in range(len(b)):\n"
    "        for j in range(i):\n"
    "            if b[i] % b[j] == 0:\n"
    "                dp[i] = max(dp[i], dp[j] + 1)\n"
    "    return max(dp) if dp else 0\n"
)
SURFACE = {"enum": SOURCE_ENUM, "dp": SOURCE_DP}


def lib(name):
    src = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == name)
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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize(
    "a, expected",
    [
        ([], 0),
        ([1], 1),
        ([2, 3, 4, 8, 9], 3),  # 2 | 4 | 8
        ([1, 2, 4, 8], 4),
        ([3, 5, 7], 1),
        ([6, 10, 15], 1),  # pairwise non-dividing
        ([12, 6, 3], 3),  # unsorted input
        ([7, 14, 28, 9], 3),
        ([1, 1, 1], 3),  # duplicates divide each other
        ([5, 5, 10], 3),
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.oracle_largest_divisible_chain_length(a) == expected


@pytest.mark.parametrize(
    "a, expected",
    [
        ([1000000], 1),
        ([2, 4, 8, 16, 5], 4),
        ([9, 3, 1], 3),
    ],
)
def test_edge_cases(a, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", expected), (name, a)


def test_library_impls_do_not_mutate_the_input():
    a = [8, 2, 4, 9, 3]
    snapshot = a[:]
    for name in impls(False):
        lib(name)(a)
        assert a == snapshot, name


def test_decoy_fails_on_its_counterexample():
    # greedy chain from the maximum: 9 -> 3, length 2, but 2 | 4 | 8 gives 3
    assert lib("largest_divisible_greedy_decoy")([2, 3, 4, 8, 9]) == 2
    assert acl.oracle_largest_divisible_chain_length([2, 3, 4, 8, 9]) == 3


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "longest")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_enumeration_to_the_dp_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_ENUM, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library largest_divisible_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["longest"]([2, 3, 4, 8, 9]) == 3
    assert namespace["longest"]([]) == 0


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) is 1..n: the chain enumeration visits every chain and rescans
    # the tail at each one, the DP does one comparison per pair
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("largest_divisible_enum"), spec, [50, 100, 200])
    fast = measure_growth(lib("largest_divisible_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
