"""Tests for the daily_temperatures problem: steps to the next strictly greater value."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "daily_temperatures"
NAN = acl.NAN
SOURCE = (
    "def warmer(t):\n"
    "    out = [0] * len(t)\n"
    "    for i in range(len(t)):\n"
    "        for j in range(i + 1, len(t)):\n"
    "            if t[j] > t[i]:\n"
    "                out[i] = j - i\n"
    "                break\n"
    "    return out\n"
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
    return acl.oracle_daily_temperatures(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle([73, 74, 75, 71, 69, 72, 76, 73]) == [1, 1, 4, 2, 1, 1, 0, 0]
    assert oracle([3, 3]) == [0, 0]  # equal is not greater
    assert oracle([1, 2, 3]) == [1, 1, 0]
    assert oracle([3, 2, 1]) == [0, 0, 0]
    assert oracle([]) == []
    assert oracle([5]) == [0]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([],),
        ([0],),
        ([1, 1],),
        ([True, 0],),
        ([1, True],),
        ([2**70, 2**70 + 1],),
        ([-3, -1, -2],),
        ([1.5, 1, 2],),
        ([0, 0, 1, 0, 0],),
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
        args = ([2, 3, 1, 4],)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("daily_equal_decoy", ([0, 0],)),
        ("daily_left_decoy", ([0, 1],)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        (list(range(n, 0, -1)),),
        (list(range(n)),),
        ([1] * n,),
        ([i % 2 for i in range(n)],),
        ([n - i if i % 2 else i for i in range(n)],),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), args) == ("ok", expected), (name, n)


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
    for args in [([73, 74, 75, 71, 69, 72, 76, 73],), ([],), ([3, 3],)]:
        assert ns["warmer"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(1500, 0, -1)),)
    slow, fast = lib("daily_scan"), lib("daily_stack")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
