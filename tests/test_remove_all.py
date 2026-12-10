"""Tests for the remove_all problem: the items of a list that are not the target, in order."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "remove_all"
NAN = acl.NAN
SOURCE = (
    "def drop_all(items, target):\n"
    "    items = list(items)\n"
    "    while target in items:\n"
    "        items.remove(target)\n"
    "    return items\n"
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
    return acl.oracle_remove_all(*fresh(args))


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
    assert oracle([1, 2, 1], 1) == [2]
    assert oracle([], 0) == []
    assert oracle([True, 1, 2], 1) == [2]  # 1 == True
    assert oracle([0, 0.0, False], 0) == []
    assert oracle([NAN, 1], NAN) == [1]  # the same NaN object: identity
    assert len(oracle([float("nan")], float("nan"))) == 1  # two NaN objects never match


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([], 0),
        ([0], 0),
        ([0], 1),
        ([0, 0], 0),
        ([1, True], 1),
        ([NAN, NAN], NAN),
        ([[0], [0], 1], [0]),
        ([2**70, 2**70], 2**70),
        (["a", "b"], "a"),
        ([-1, 1], -1),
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
        args = ([1, 2, 1], 1)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("remove_all_once_decoy", ([1, 1], 1)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ([0] * n, 0),
        ([1] * n, 0),
        ([i % 3 for i in range(n)], 2),
        (list(range(n)), n - 1),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), (name, n, args)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library remove_all_filter"
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [
        ([1, 2, 1], 1),
        ([], 0),
        ([0, 0, 0], 0),
    ]:
        assert ns["drop_all"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ([0] * 20000, 0)
    slow, fast = lib("remove_all_while_in"), lib("remove_all_filter")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
