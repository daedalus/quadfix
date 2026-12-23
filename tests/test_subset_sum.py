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
    "        if 0 <= x <= target:\n"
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
    assert dyn["replacement"]["origin"] == "synthesized by CEGIS"  # the bitset-state sketch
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


# -- sparse sums and meet in the middle ----------------------------------------
SPARSE_IMPLS = ["subset_sum_sparse", "subset_sum_mitm"]
BIG = 10**12


def brute(arr, target):
    # independent of the library and of the oracle: every mask by hand
    return any(
        sum(x for i, x in enumerate(arr) if mask >> i & 1) == target
        for mask in range(1 << len(arr))
    )


@pytest.mark.parametrize("name", SPARSE_IMPLS)
def test_sparse_impls_match_brute_force_on_huge_values(name):
    # values near 10**12: the bitset DP would need a 10**12-bit integer
    arr = [BIG + 7 * i * i for i in range(9)] + [3, 5, 11]
    reachable = sum(arr[i] for i in (0, 3, 4, 9, 11))
    fn = lib(name)
    assert brute(arr, reachable) is True
    assert fn(arr, reachable) is True
    for target in (reachable + 1, reachable - 1, reachable + 2):
        assert fn(arr, target) is brute(arr, target), target
    assert fn(arr, 0) is True
    assert fn(arr, BIG * 100) is False


@pytest.mark.parametrize("name", SPARSE_IMPLS)
def test_sparse_impls_edge_cases(name):
    fn = lib(name)
    assert fn([], 0) is True
    assert fn([], 1) is False
    assert fn([5], -1) is False  # negative target
    assert fn([0, 0, 0], 0) is True
    assert fn([0, 0, 0], 1) is False
    assert fn([7, 7, 7], 14) is True  # all equal
    assert fn([7, 7, 7], 21) is True
    assert fn([7, 7, 7], 22) is False
    assert fn([True, True], 2) is True  # True == 1
    assert fn([2], 4) is False  # an element is used at most once


# -- falsification: each decoy is kept for a reason ----------------------------
def test_sparse_decoys_fail_on_their_counterexamples():
    # reuse: one 2 cannot make 4
    assert lib("subset_sum_sparse_reuse_decoy")([2], 4) is True
    assert acl.oracle_is_sum_subset([2], 4) is False
    # the empty subset: sums to 0 on its own
    assert lib("subset_sum_mitm_nonempty_decoy")([], 0) is False
    assert acl.oracle_is_sum_subset([], 0) is True


# -- adversarial: a split point between equal halves must not lose a pair -------
@pytest.mark.parametrize("n", range(0, 9))
def test_mitm_every_target_at_every_length(n):
    arr = [3, 3, 5, 8, 8, 13, 21, 21][:n]
    fn = lib("subset_sum_mitm")
    for target in range(sum(arr) + 2):
        assert fn(arr, target) is brute(arr, target), (arr, target)


# -- growth: linear on the fixed-target worst shape, and still the DP wins ------
@pytest.mark.parametrize("name", SPARSE_IMPLS)
def test_growth_sparse_impls_linear(name):
    spec = acl.SPECS[SPEC]
    assert measure_growth(lib(name), spec, [50, 100, 200, 400]).label == "~n"


def test_run_still_rewrites_to_a_bitset_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    origin = report["functions"][0]["dynamic"]["replacement"]["origin"]
    assert origin == "synthesized by CEGIS"  # the bitset-state sketch, not the library DP
    can = namespace_of(out.read_text())["can"]
    assert can([10**20, 7], 10**20 + 7) is True  # one bit per sum: OverflowError
    assert can([10**20, 7], 7) is True


# -- items and targets far apart ---------------------------------------------
def test_regression_item_far_above_the_target():
    assert acl.oracle_is_sum_subset([10**20], 1) is False  # control
    for name in impls(False):
        assert lib(name)([1, 10**20, 2], 3) is True, name
    with pytest.raises(OverflowError):
        lib("subset_sum_hugeshift_decoy")([10**20], 1)


def test_regression_huge_target_needs_no_bit_per_sum():
    # one bit per sum up to 10**20 raised OverflowError
    big = 10**20
    assert lib("subset_sum_dp")([big, 7, 5], big + 5) is True
    assert lib("subset_sum_dp")([big, 7, 5], big + 6) is False
