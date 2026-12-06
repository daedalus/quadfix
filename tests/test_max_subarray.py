"""Tests for the max_subarray problem: largest sum of a non-empty contiguous run (0 if empty)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "max_subarray"
NAN = acl.NAN
SOURCE = (
    "def best_run(a):\n"
    "    best = None\n"
    "    for i in range(len(a)):\n"
    "        total = 0\n"
    "        for j in range(i, len(a)):\n"
    "            total += a[j]\n"
    "            if best is None or total > best:\n"
    "                best = total\n"
    "    return 0 if best is None else best\n"
)


class Off(int):
    """An int whose + is off by one: a running sum diverges from sum()."""

    def __add__(self, other):
        return Off(int(self) + int(other) + 1)

    __radd__ = __add__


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
    assert acl.oracle_max_subarray([-2, 1, -3, 4, -1, 2, 1, -5, 4]) == 6  # [4, -1, 2, 1]
    assert acl.oracle_max_subarray([-3, -1, -2]) == -1  # non-empty: the least bad element
    assert acl.oracle_max_subarray([5]) == 5
    assert acl.oracle_max_subarray([]) == 0
    assert acl.oracle_max_subarray([2, -5, 3]) == 3  # starts after index 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [0],
        [-1],
        [-1, -1, -1],
        [0, 0, 0],
        [True, False, True],
        [0.1, 0.2, -0.3, 0.7],
        [1, NAN, 2],
        [2**70, -(2**70), 1],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.oracle_max_subarray(list(a))
    for name in impls(False):
        got = acl.run_safe(lib(name), (list(a),))
        assert got[0] == "ok" and (got[1] == expected or got[1] is expected), (name, a)


def test_float_sums_keep_sum_rounding():
    a = [0.1, 0.2, 0.3, -1e16, 1e16, 0.1]
    expected = acl.oracle_max_subarray(list(a))
    assert acl.oracle_max_subarray(list(a)) == expected  # control
    for name in impls(False):
        assert lib(name)(list(a)) == expected, name


def test_int_subclass_takes_the_exact_path():
    a = [Off(1), Off(-5), Off(2)]
    expected = acl.oracle_max_subarray(list(a))
    for name in impls(False):
        assert lib(name)(list(a)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # empty subarray allowed: an all-negative list gives 0, not its largest element
    assert lib("subarray_empty_decoy")([-1]) != acl.oracle_max_subarray([-1])
    # only runs starting at index 0 are tried
    assert lib("subarray_prefix_decoy")([2, -5, 3]) != acl.oracle_max_subarray([2, -5, 3])


# -- adversarial: negatives everywhere, the best run in the middle ---------------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65])
def test_adversarial_shapes(n):
    shapes = [
        [-1] * n,
        [-(i + 1) for i in range(n)],
        [(-1) ** i * (i + 1) for i in range(n)],
        [-10] * (n // 2) + [3] * n + [-10] * (n // 2),
    ]
    for a in shapes:
        expected = acl.oracle_max_subarray(list(a))
        for name in impls(False):
            assert lib(name)(list(a)) == expected, (name, n, a[:4])


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()


def test_replacement_is_faster_on_a_long_list():
    a = [(-1) ** i * (i % 7) for i in range(1500)]
    slow, fast = lib("subarray_pairs"), lib("subarray_kadane")
    t0 = time.perf_counter()
    expected = slow(list(a))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(list(a))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
