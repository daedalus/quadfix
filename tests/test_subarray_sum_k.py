"""Tests for the subarray_sum_k problem: how many non-empty contiguous runs sum to k."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "subarray_sum_k"
NAN = acl.NAN
SOURCE = (
    "def runs_with_sum(a, k):\n"
    "    count = 0\n"
    "    for i in range(len(a)):\n"
    "        total = 0\n"
    "        for j in range(i, len(a)):\n"
    "            total += a[j]\n"
    "            if total == k:\n"
    "                count += 1\n"
    "    return count\n"
)


class Off(int):
    """An int whose + and - are off by one: prefix differences cannot be trusted."""

    def __add__(self, other):
        return Off(int(self) + int(other) + 1)

    __radd__ = __add__

    def __sub__(self, other):
        return Off(int(self) - int(other) + 1)

    __hash__ = int.__hash__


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


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_subarray_sum_k([1, 1, 1], 2) == 2
    assert acl.oracle_subarray_sum_k([1, -1, 1, -1], 0) == 4  # negatives: windows overlap
    assert acl.oracle_subarray_sum_k([0, 0, 0], 0) == 6  # every non-empty run of zeros
    assert acl.oracle_subarray_sum_k([], 0) == 0  # no non-empty run, the empty one is not counted
    assert acl.oracle_subarray_sum_k([3], 3) == 1
    assert acl.oracle_subarray_sum_k([3], -3) == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], 0),
        ([], 5),
        ([0], 0),
        ([5, 5, 5], 10),
        ([-1, -1], -2),
        ([True, 1, 0], 1),
        ([0.5, 0.5, 1], 1),
        ([1, 2, 3], 2.0),
        ([1, NAN, 2], 3),
        ([2**70, -(2**70), 1], 1),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.oracle_subarray_sum_k(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), (name, args)


def test_int_subclass_takes_the_exact_path():
    args = ([Off(1), Off(2), Off(3)], Off(3))
    expected = acl.oracle_subarray_sum_k(*acl.copy_args(args))
    assert acl.oracle_subarray_sum_k(*acl.copy_args(args)) == expected  # control
    for name in impls(False):
        assert lib(name)(*acl.copy_args(args)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # a sliding window holds one run per right edge: negatives and zeros break that
    assert lib("subk_window_decoy")([1, -1], 0) != acl.oracle_subarray_sum_k([1, -1], 0)
    assert lib("subk_window_decoy")([0, 0], 0) != acl.oracle_subarray_sum_k([0, 0], 0)
    # no {0: 1} seed: runs that start at index 0 are never counted
    assert lib("subk_noseed_decoy")([2], 2) != acl.oracle_subarray_sum_k([2], 2)


# -- adversarial: zeros, alternating signs, one target hit many times ------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        ([0] * n, 0),
        ([(-1) ** i for i in range(n)], 0),
        ([(-1) ** i for i in range(n)], 1),
        ([1] * n, max(1, n // 2)),
        (list(range(-n, n)), 0),
    ]
    for a, k in cases:
        expected = acl.oracle_subarray_sum_k(list(a), k)
        for name in impls(False):
            assert lib(name)(list(a), k) == expected, (name, n, k)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()


def test_replacement_is_faster_on_a_long_list():
    a = [(-1) ** i * (i % 5) for i in range(1500)]
    slow, fast = lib("subk_pairs"), lib("subk_prefix")
    t0 = time.perf_counter()
    expected = slow(list(a), 3)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(list(a), 3)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
