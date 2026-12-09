"""Tests for partition_count: number of partitions of n, order irrelevant."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "partition_count"
SOURCE_REC = (
    "def count_partitions(n):\n"
    "    def rec(remaining, largest):\n"
    "        if remaining == 0:\n"
    "            return 1\n"
    "        total = 0\n"
    "        for part in range(1, min(largest, remaining) + 1):\n"
    "            total += rec(remaining - part, part)\n"
    "        return total\n"
    "    return rec(n, n)\n"
)
SOURCE_DP = (
    "def count_partitions(n):\n"
    "    dp = [0] * (n + 1)\n"
    "    dp[0] = 1\n"
    "    for part in range(1, n + 1):\n"
    "        for s in range(part, n + 1):\n"
    "            dp[s] += dp[s - part]\n"
    "    return dp[n]\n"
)
SURFACE = {"rec": SOURCE_REC, "dp": SOURCE_DP}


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
    "n, expected",
    [
        (0, 1),  # the empty partition
        (1, 1),
        (2, 2),
        (3, 3),
        (4, 5),
        (5, 7),
        (6, 11),
        (7, 15),
        (10, 42),
        (20, 627),
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_partition_count(n) == expected


@pytest.mark.parametrize(
    "n, expected",
    [
        (8, 22),
        (9, 30),
        (12, 77),
        (15, 176),
    ],
)
def test_edge_cases(n, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), (name, n)


def test_decoy_fails_on_its_counterexample():
    # parts >= 2 only: of the seven partitions of 5 only [5] and [3, 2] remain
    assert lib("partition_count_no_ones_decoy")(5) == 2
    assert acl.oracle_partition_count(5) == 7


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "count_partitions")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_dp_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_REC, opts(rewrite=str(out)))
    dyn = next(f for f in report["functions"] if f["name"] == "count_partitions")["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library partition_count_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["count_partitions"](5) == 7
    assert namespace["count_partitions"](0) == 1


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) is n // 8: the unmemoized recursion revisits every sub-partition
    # (exponential in the value), the DP relaxes n^2 cells (quadratic)
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("partition_count_rec"), spec, [50, 100, 200])
    fast = measure_growth(lib("partition_count_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
