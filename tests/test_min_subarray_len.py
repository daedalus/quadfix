"""Tests for the min_subarray_len problem: shortest subarray with sum at least t."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "min_subarray_len"
NAN = acl.NAN
SOURCE = (
    "def shortest(a, t):\n"
    "    best = 0\n"
    "    for i in range(len(a)):\n"
    "        total = 0\n"
    "        for j in range(i, len(a)):\n"
    "            total += a[j]\n"
    "            if total >= t:\n"
    "                if best == 0 or j - i + 1 < best:\n"
    "                    best = j - i + 1\n"
    "                break\n"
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


def oracle(*args):
    return acl.oracle_min_subarray_len(*[list(a) if isinstance(a, list) else a for a in args])


def fresh(args):
    return [list(a) if isinstance(a, list) else a for a in args]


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
    assert oracle([2, 3, 1, 2, 4, 3], 7) == 2  # [4, 3]
    assert oracle([1, 4, 4], 4) == 1
    assert oracle([1] * 8, 11) == 0  # out of reach
    assert oracle([5], 5) == 1
    assert oracle([], 1) == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], 1),
        ([], 0),
        ([5], 5),
        ([5], 6),
        ([2], 1),
        ([0, 0], 1),
        ([1, 0, 1], 2),
        ([-1, 5], 4),
        ([3, -1, 3], 5),
        ([2], 0),
        ([2], -1),
        ([True, 1], 2),
        ([2**70, 1], 2**70),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), args)
        assert got == ("ok", expected), (name, args)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ([2, 3, 1, 2, 4, 3], 7)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("minlen_exact_decoy", ([2], 1)),
        ("minlen_shrink_once_decoy", ([1, 1, 5], 5)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ([1] * n, n + 1),
        ([1] * n, n),
        ([1] * n, 1),
        ([0] * n, 1),
        (list(range(n)), n),
        ([n] + [1] * n, n),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), args) == ("ok", expected), (name, n)


def test_negative_items_and_non_positive_targets_keep_the_scan():
    # shrinking a window is only sound for items >= 0 and t >= 1
    for args in [([-5, 1, 1, 8], 2), ([4, -3, 4], 5), ([1, 2], 0), ([1, 2], -4)]:
        assert acl.run_safe(lib("minlen_window"), args) == ("ok", oracle(*args)), args


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [([2, 3, 1, 2, 4, 3], 7), ([], 1), ([1, 4, 4], 4)]:
        assert ns["shortest"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ([1] * 1500, 1501)
    slow, fast = lib("minlen_all_starts"), lib("minlen_window")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
