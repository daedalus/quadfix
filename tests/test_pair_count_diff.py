"""Tests for the pair_count_diff problem: pairs i < j with a[j] - a[i] == k."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "pair_count_diff"
NAN = acl.NAN
SOURCE = (
    "def count_gaps(a, k):\n"
    "    count = 0\n"
    "    for i in range(len(a)):\n"
    "        for j in range(i + 1, len(a)):\n"
    "            if a[j] - a[i] == k:\n"
    "                count += 1\n"
    "    return count\n"
)


class Off(int):
    """An int whose - is off by one: a lookup of x - k cannot be trusted."""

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
    assert acl.oracle_pair_count_diff([1, 5, 3, 4, 2], 2) == 1  # (1, 3); (5, 3) runs the wrong way
    assert acl.oracle_pair_count_diff([3, 1], 2) == 0  # a[j] - a[i] = -2: order matters
    assert acl.oracle_pair_count_diff([3, 1], -2) == 1
    assert acl.oracle_pair_count_diff([7, 7, 7], 0) == 3  # C(3, 2): i < j, not i == j
    assert acl.oracle_pair_count_diff([], 0) == 0
    assert acl.oracle_pair_count_diff([4], 0) == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], 0),
        ([1], 0),
        ([1, 1], 0),
        ([1, 1, 1, 1], 0),
        ([1, 2, 3], -1),
        ([2, 1], -1),
        ([True, 0, 1], 1),
        ([0.5, 1.5, 2.5], 1),
        ([1, 2, 3], 1.0),
        ([1, NAN, 2], 1),
        ([-3, -1, 1], 2),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.oracle_pair_count_diff(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), (name, args)


def test_int_subclass_takes_the_exact_path():
    args = ([Off(1), Off(3), Off(5)], Off(2))
    expected = acl.oracle_pair_count_diff(*acl.copy_args(args))
    assert acl.oracle_pair_count_diff(*acl.copy_args(args)) == expected  # control
    for name in impls(False):
        assert lib(name)(*acl.copy_args(args)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # an item pairs with itself at k == 0 when it is counted before the lookup
    assert lib("pairdiff_self_decoy")([1], 0) != acl.oracle_pair_count_diff([1], 0)
    # counts are multiplied without regard to order: k == 0 doubles, and [3, 1], 2 hits
    assert lib("pairdiff_unordered_decoy")([3, 1], 2) != acl.oracle_pair_count_diff([3, 1], 2)
    assert lib("pairdiff_unordered_decoy")([1, 1], 0) != acl.oracle_pair_count_diff([1, 1], 0)


# -- adversarial: one value repeated, both signs of k ----------------------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        ([5] * n, 0),
        (list(range(n)), 1),
        (list(range(n, 0, -1)), 1),
        (list(range(n, 0, -1)), -1),
        ([i % 3 for i in range(n)], 0),
        ([i % 3 for i in range(n)], -2),
    ]
    for a, k in cases:
        expected = acl.oracle_pair_count_diff(list(a), k)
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
    a = [i % 50 for i in range(1500)]
    slow, fast = lib("pairdiff_pairs"), lib("pairdiff_counter")
    t0 = time.perf_counter()
    expected = slow(list(a), 3)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(list(a), 3)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
