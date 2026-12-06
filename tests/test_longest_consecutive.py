"""Tests for the longest_consecutive problem: longest run x, x+1, ... present in the list."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "longest_consecutive"
NAN = acl.NAN
SOURCE = (
    "def longest_run(a):\n"
    "    best = 0\n"
    "    for x in a:\n"
    "        run = 1\n"
    "        while x + run in a:\n"
    "            run += 1\n"
    "        if run > best:\n"
    "            best = run\n"
    "    return best\n"
)


class Off(int):
    """An int whose + and - are off by one: x + 1 and x - 1 name the wrong value."""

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
    assert acl.oracle_longest_consecutive([100, 4, 200, 1, 3, 2]) == 4  # 1, 2, 3, 4
    assert acl.oracle_longest_consecutive([1, 2, 2, 3]) == 3  # duplicates count once
    assert acl.oracle_longest_consecutive([5, 5, 5]) == 1
    assert acl.oracle_longest_consecutive([]) == 0
    assert acl.oracle_longest_consecutive([-2, -1, 0, 1]) == 4  # negatives
    assert acl.oracle_longest_consecutive([1, 3, 5]) == 1  # gaps break the run


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [7],
        [4, 4, 4],
        [3, 2, 1],
        [-1, 0, 1],
        [True, 2, 3],  # 1 == True
        [0, True, 1, 2],
        [1.0, 2, 3],
        [1, NAN, 2],
        [2**70, 2**70 + 1],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.oracle_longest_consecutive(list(a))
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(a),)) == ("ok", expected), (name, a)


def test_int_subclass_takes_the_exact_path():
    a = [Off(1), Off(2), Off(5)]
    expected = acl.oracle_longest_consecutive(list(a))
    assert acl.oracle_longest_consecutive(list(a)) == expected  # control
    for name in impls(False):
        assert lib(name)(list(a)) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # a duplicate resets the run in the sorted scan
    assert lib("consec_sorted_decoy")([1, 2, 2, 3]) != acl.oracle_longest_consecutive([1, 2, 2, 3])
    # a duplicate lengthens the run when equal neighbours are accepted
    assert lib("consec_dupcount_decoy")([1, 1]) != acl.oracle_longest_consecutive([1, 1])


# -- adversarial: one long run, many short ones, duplicates and shuffles ---------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65])
def test_adversarial_shapes(n):
    shapes = [
        list(range(n)),
        list(range(n, 0, -1)),
        [x for x in range(n) for _ in (0, 1)],  # every value twice
        [2 * i for i in range(n)],  # all gaps
        [(i * 7) % n for i in range(n)],  # a shuffle of 0..n-1 when gcd(7, n) = 1
        list(range(n)) + [n + 1] + list(range(n + 3, 2 * n + 3)),
    ]
    for a in shapes:
        expected = acl.oracle_longest_consecutive(list(a))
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
    a = list(range(800))
    slow, fast = lib("consec_scan"), lib("consec_set")
    t0 = time.perf_counter()
    expected = slow(list(a))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(list(a))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
