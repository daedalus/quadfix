"""Tests for range_sum_queries: one prefix-sum table instead of a slice sum per query."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "range_sum_queries"
SURFACE = (
    "def answer(xs, qs):\n"
    "    out = []\n"
    "    for lo, hi in qs:\n"
    "        out.append(sum(xs[lo:hi]))\n"
    "    return out\n"
)


def reference(a, queries):
    """Explicit index loop over normalised bounds (Rule 27)."""
    n = len(a)
    out = []
    for lo, hi in queries:
        lo = max(0, lo + n) if lo < 0 else min(lo, n)
        hi = max(0, hi + n) if hi < 0 else min(hi, n)
        total = 0
        for i in range(lo, hi):
            total += a[i]
        out.append(total)
    return out


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    ([], [], []),
    ([], [(0, 3)], [0]),
    ([1, 2, 3], [(0, 2), (1, 3)], [3, 5]),
    ([1, 2, 3], [(-1, 5), (-9, 9)], [3, 6]),
    ([1, 2, 3], [(2, 1), (3, 3)], [0, 0]),  # empty slices
    ([1, 2, 3], [(0, -1)], [3]),
    ([True, True, -4], [(0, 3)], [-2]),
]


@pytest.mark.parametrize("a, queries, want", HAND)
def test_values_by_hand(a, queries, want):
    assert acl.SPECS[SPEC].oracle(a, queries) == want
    assert reference(a, queries) == want
    assert lib("rsq_prefix")(a, queries) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # raw bounds index the prefix table: -1 is its last entry, not len - 1
    assert lib("rsq_raw_index_decoy")([1, 2], [(-1, 2)]) == [0]
    assert reference([1, 2], [(-1, 2)]) == [2]


# -- adversarial: floats keep the slice sums, many queries, huge ints --------
@pytest.mark.parametrize(
    "a, queries",
    [
        ([0.1, 0.2, 0.3, 1e16, -1e16], [(0, 5), (1, 4), (-2, 5)] * 5),
        ([10**30, -(10**30), 7], [(0, 3), (1, 2), (0, 1)] * 4),
        (list(range(500)), [(i, 500 - i) for i in range(500)]),
        (list(range(10)), [(i, j) for i in range(-12, 12) for j in range(-12, 12)]),
    ],
)
def test_adversarial_inputs(a, queries):
    got = lib("rsq_prefix")(a, queries)
    assert repr(got) == repr(lib("rsq_slices")(a, queries))
    if all(isinstance(x, int) for x in a):
        assert got == reference(a, queries)


def test_non_int_bounds_keep_the_slice_semantics():
    # None and bool bounds are valid slice bounds; the fallback keeps them
    a = [1, 2, 3, 4]
    queries = [(None, 2), (True, None)] * 6
    assert lib("rsq_prefix")(a, queries) == [3, 9] * 6


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library rsq_prefix"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["answer"]([1, 2, 3], [(0, 2), (-1, 5)]) == [3, 3]
