"""Tests for the kth_largest problem: the k-th largest item, duplicates counted."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "kth_largest"
NAN = acl.NAN
SOURCE = (
    "def kth_biggest(nums, k):\n"
    "    pool = list(nums)\n"
    "    for _ in range(k - 1):\n"
    "        pool.remove(max(pool))\n"
    "    return max(pool)\n"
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


def fresh(args):
    return [list(a) if isinstance(a, list) else a for a in args]


def oracle(*args):
    return acl.oracle_kth_largest(*fresh(args))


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
def test_oracle_values_by_hand():
    assert oracle([3, 2, 1, 5, 6, 4], 2) == 5
    assert oracle([3, 2, 3, 1, 2, 4, 5, 5, 6], 4) == 4
    assert oracle([1], 1) == 1
    assert oracle([2, 2, 1], 2) == 2  # duplicates count
    assert oracle([True, 0], 1) == 1


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([0], 1),
        ([1, 1], 2),
        ([1, True], 1),
        ([-1, -2], 2),
        ([0.5, 1], 1),
        ([0.5, 1], 2),
        ([2**70, 1], 1),
        ([3, 3, 3], 3),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), fresh(args))
        assert got == ("ok", expected), (name, args)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ([3, 2, 1, 5, 6, 4], 2)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("kth_largest_distinct_decoy", ([1, 1], 2)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        (list(range(n)), n // 2),
        ([1] * n, n),
        (list(range(n, 0, -1)), 1),
        ([i % 3 for i in range(n)], n),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), (name, n, args)


@pytest.mark.parametrize(
    "args",
    [
        ([NAN] + list(range(40)), 20),
        (list(range(20)), 21),
        (list(range(20)), 0),
        ([], 1),
        (list(range(20)), 16.0),
    ],
)
def test_out_of_domain_keeps_the_loop(args):
    # NaN items and k outside 1..len(a): the reference loop decides, raising included
    fast = acl.run_safe(lib("kth_largest_heap"), fresh(args))
    assert fast == acl.run_safe(lib("kth_largest_remove_max"), fresh(args))


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library kth_largest_heap"
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [
        ([3, 2, 1, 5, 6, 4], 2),
        ([1], 1),
        ([2, 2, 1], 2),
    ]:
        assert ns["kth_biggest"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(4000)), 2000)
    slow, fast = lib("kth_largest_remove_max"), lib("kth_largest_heap")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
