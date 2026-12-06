"""Tests for the lis_length problem: length of the longest strictly increasing subsequence."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "lis_length"
NAN = acl.NAN
SOURCE = (
    "def longest_run(a):\n"
    "    best = []\n"
    "    for i in range(len(a)):\n"
    "        run = 1\n"
    "        for j in range(i):\n"
    "            if a[j] < a[i] and best[j] + 1 > run:\n"
    "                run = best[j] + 1\n"
    "        best.append(run)\n"
    "    return max(best) if best else 0\n"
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
    assert acl.oracle_lis_length([10, 9, 2, 5, 3, 7, 101, 18]) == 4  # 2, 3, 7, 18
    assert acl.oracle_lis_length([]) == 0
    assert acl.oracle_lis_length([7]) == 1
    assert acl.oracle_lis_length([2, 2, 2]) == 1  # strict: ties do not extend
    assert acl.oracle_lis_length([1, 2, 3, 4]) == 4
    assert acl.oracle_lis_length([4, 3, 2, 1]) == 1


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a",
    [
        [],
        [1],
        [4, 4, 4],
        [3, 2, 1],
        [-5, -1, -3, 0],
        [True, False, True, 2],
        [0.1, 0.2, 0.15, 0.7],
        [1, NAN, 5],
        [NAN, NAN],
        [1, 2**70, -(2**70), 2**71],
        [1, 1.0, 2],
    ],
)
def test_edge_cases_match_oracle(a):
    expected = acl.oracle_lis_length(list(a))
    for name in impls(False):
        got = acl.run_safe(lib(name), (list(a),))
        assert got == ("ok", expected), (name, a)


def test_unorderable_input_raises_like_the_oracle():
    a = [1, "x", 2]
    with pytest.raises(TypeError):
        acl.oracle_lis_length(list(a))
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(a),))[0] != "ok", name


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        a = [3, 1, 4, 1, 5, 9, 2, 6]
        lib(name)(a)
        assert a == [3, 1, 4, 1, 5, 9, 2, 6], name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # bisect_right: an equal value extends a run
    assert lib("lis_nonstrict_decoy")([1, 1]) != acl.oracle_lis_length([1, 1])
    # append-only tails: the later 0 -> 1 never replaces the first tail
    assert lib("lis_greedy_decoy")([1, 0, 1]) != acl.oracle_lis_length([1, 0, 1])


# -- adversarial: shapes where ties and order decide ---------------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for a in (list(range(n)), list(range(n, 0, -1)), [1] * n, [i % 2 for i in range(n)]):
        expected = acl.oracle_lis_length(list(a))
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
    assert namespace["longest_run"]([3, 1, 2, 1, 5]) == 3


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(1500)),)
    slow, fast = lib("lis_dp"), lib("lis_patience")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
