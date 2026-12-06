"""Tests for the min_pair_diff problem: smallest |a[j] - a[i]| over i < j, None without a pair."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "min_pair_diff"
NAN = acl.NAN
SOURCE = (
    "def closest(a):\n"
    "    best = None\n"
    "    for i in range(len(a)):\n"
    "        for j in range(i + 1, len(a)):\n"
    "            d = abs(a[j] - a[i])\n"
    "            if best is None or d < best:\n"
    "                best = d\n"
    "    return best\n"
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


class Off(int):
    """An int whose - is off by one: sorted neighbours cannot be trusted with it."""

    def __sub__(self, other):
        return Off(int(self) - int(other) + 1)


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_min_pair_diff([4, 9, 1, 8]) == 1  # 9 and 8, far apart in the list
    assert acl.oracle_min_pair_diff([1, 10, 2]) == 1
    assert acl.oracle_min_pair_diff([5, 5]) == 0
    assert acl.oracle_min_pair_diff([]) is None
    assert acl.oracle_min_pair_diff([7]) is None
    assert acl.oracle_min_pair_diff([-3, 3]) == 6


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [1],
        [4, 4, 4],
        [3, 2, 1],
        [-5, -1, -3, 0],
        [True, False, True],
        [0.1, 0.2, 0.7],
        [1, 2**70, -(2**70)],
        [1, 1.0, 3],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.oracle_min_pair_diff(list(a))
    for name in impls(False):
        got = acl.run_safe(lib(name), (list(a),))
        assert got[0] == "ok" and (got[1] == expected or got[1] is expected), (name, a)


def test_nan_result_matches_the_oracle():
    a = [1, NAN, 5]
    expected = acl.oracle_min_pair_diff(list(a))
    assert expected != expected  # control: the oracle itself returns NaN
    for name in impls(False):
        got = lib(name)(list(a))
        assert got != got, name


def test_int_subclass_takes_the_exact_path():
    a = [Off(9), Off(1), Off(2)]
    expected = acl.oracle_min_pair_diff(list(a))
    assert acl.oracle_min_pair_diff(list(a)) == expected  # control
    for name in impls(False):
        assert lib(name)(list(a)) == expected, name


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        a = [3, 1, 4, 1, 5, 9, 2, 6]
        lib(name)(a)
        assert a == [3, 1, 4, 1, 5, 9, 2, 6], name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # adjacent in the original order: 1 and 2 are not neighbours
    assert lib("closest_original_decoy")([1, 9, 2]) != acl.oracle_min_pair_diff([1, 9, 2])
    # no pair is None, not 0
    assert lib("closest_zero_decoy")([]) != acl.oracle_min_pair_diff([])


# -- adversarial: shapes where ties and order decide ---------------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for a in (list(range(n)), list(range(n, 0, -1)), [1] * n, [i % 2 for i in range(n)]):
        expected = acl.oracle_min_pair_diff(list(a))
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
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert namespace["closest"]([4, 9, 1, 8]) == 1


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(0, 3000, 2)),)
    slow, fast = lib("closest_pairs"), lib("closest_sorted")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
