"""Tests for the count_inversions problem: number of pairs i < j with a[i] > a[j]."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "count_inversions"
NAN = acl.NAN
SOURCE = (
    "def count_inv(a):\n"
    "    total = 0\n"
    "    for i in range(len(a)):\n"
    "        for j in range(i + 1, len(a)):\n"
    "            if a[i] > a[j]:\n"
    "                total += 1\n"
    "    return total\n"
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


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_count_inversions([2, 4, 1, 3, 5]) == 3  # (2,1) (4,1) (4,3)
    assert acl.oracle_count_inversions([5, 4, 3, 2, 1]) == 10
    assert acl.oracle_count_inversions([1, 2, 3]) == 0
    assert acl.oracle_count_inversions([2, 2, 2]) == 0  # ties are not inversions
    assert acl.oracle_count_inversions([]) == 0
    assert acl.oracle_count_inversions([1]) == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [1],
        [4, 4, 4],
        [3, 2, 1],
        [-5, -1, -3, 0],
        [True, False, True, 0],
        [0.3, 0.2, 0.1],
        [3, NAN, 1],
        [NAN, 2, 1, NAN],
        [2**70, 1, -(2**70)],
        [1, 1.0, 0],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.oracle_count_inversions(list(a))
    for name in impls(False):
        got = acl.run_safe(lib(name), (list(a),))
        assert got == ("ok", expected), (name, a)


def test_unorderable_input_raises_like_the_oracle():
    a = [2, "x", 1]
    with pytest.raises(TypeError):
        acl.oracle_count_inversions(list(a))
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(a),))[0] != "ok", name


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        a = [3, 1, 4, 1, 5, 9, 2, 6]
        lib(name)(a)
        assert a == [3, 1, 4, 1, 5, 9, 2, 6], name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # neighbours only: [1, 0, 0] has two inversions
    assert lib("inversions_adjacent_decoy")([1, 0, 0]) != acl.oracle_count_inversions([1, 0, 0])
    # ties jump: [0, 0] has none
    assert lib("inversions_ties_decoy")([0, 0]) != acl.oracle_count_inversions([0, 0])


# -- adversarial: run lengths that are not powers of two, ties everywhere ------
@pytest.mark.parametrize("n", [2, 3, 5, 10, 33, 65])
def test_adversarial_shapes(n):
    for a in (list(range(n)), list(range(n, 0, -1)), [1] * n, [i % 2 for i in range(n)]):
        expected = acl.oracle_count_inversions(list(a))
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
    assert namespace["count_inv"]([2, 4, 1, 3, 5]) == 3


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(1500, 0, -1)),)
    slow, fast = lib("inversions_pairs"), lib("inversions_merge")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
