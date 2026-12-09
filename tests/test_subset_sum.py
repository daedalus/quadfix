"""Tests for subset_sum: can some subset of arr sum to required_sum?"""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "subset_sum"
SOURCE_RECURSIVE = (
    "def can(arr, target):\n"
    "    n = len(arr)\n"
    "    def rec(i, remaining):\n"
    "        if remaining == 0:\n"
    "            return True\n"
    "        if remaining < 0 or i == n:\n"
    "            return False\n"
    "        return rec(i + 1, remaining) or rec(i + 1, remaining - arr[i])\n"
    "    return rec(0, target)\n"
)
SOURCE_TABLE = (
    "def can(arr, target):\n"
    "    if target < 0:\n"
    "        return False\n"
    "    reach = [False] * (target + 1)\n"
    "    reach[0] = True\n"
    "    for x in arr:\n"
    "        for s in range(target, x - 1, -1):\n"
    "            if reach[s - x]:\n"
    "                reach[s] = True\n"
    "    return reach[target]\n"
)
SOURCE_BITS = (
    "def can(arr, target):\n"
    "    if target < 0:\n"
    "        return False\n"
    "    bits = 1\n"
    "    mask = (1 << (target + 1)) - 1\n"
    "    for x in arr:\n"
    "        if x >= 0:\n"
    "            bits = (bits | (bits << x)) & mask\n"
    "    return (bits >> target) & 1 == 1\n"
)
SURFACE = {
    "recursive": SOURCE_RECURSIVE,
    "table": SOURCE_TABLE,
    "bits": SOURCE_BITS,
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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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
    "arr, required_sum, expected",
    [
        ([], 0, True),  # the empty subset
        ([], 1, False),
        ([5], 5, True),
        ([5], 4, False),
        ([2, 4, 6, 8], 14, True),  # 6 + 8
        ([2, 4, 6, 8], 5, False),
        ([6, 5, 5], 10, True),  # 5 + 5, not 6 + stranded 4
        ([3, 3, 3], 9, True),
        ([3, 3, 3], 4, False),
        ([0, 5], 5, True),
    ],
)
def test_oracle_values_by_hand(arr, required_sum, expected):
    assert acl.oracle_is_sum_subset(arr, required_sum) is expected


# -- edge cases (Rule 29): empty arr, zero element, duplicates, bools --------
@pytest.mark.parametrize(
    "arr, required_sum, expected",
    [
        ([], 0, True),
        ([], 3, False),
        ([0], 0, True),
        ([0, 0], 1, False),
        ([4, 4, 4], 8, True),  # all equal, duplicates
        ([True, True], 1, True),  # True == 1
        ([1, 2, 3], 6, True),
        ([1, 2, 3], 7, False),
    ],
)
def test_edge_cases(arr, required_sum, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (arr, required_sum)) == ("ok", expected), (
            name,
            arr,
            required_sum,
        )


# -- falsification: the greedy largest-first fit decoy is kept ----------------
def test_decoy_fails_on_its_counterexample():
    # greedy takes 6 and strands 4: False, but 5 + 5 = 10
    assert lib("subset_sum_greedy_decoy")([6, 5, 5], 10) is False
    assert acl.oracle_is_sum_subset([6, 5, 5], 10) is True


# -- wiring: --run identifies every user form ------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "can")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_bitset_dp(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library subset_sum_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["can"]([6, 5, 5], 10) is True
    assert namespace["can"]([2, 4, 6, 8], 5) is False
    assert namespace["can"]([], 0) is True


# -- growth: try-all recursion is quadratic on the worst shape, DP linear -------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("subset_sum_rec"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("subset_sum_dp"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
