"""Tests for the move_zeroes problem: nonzero items first in order, then the zeros."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "move_zeroes"
NAN = acl.NAN
SOURCE = (
    "def squeeze(a):\n"
    "    i = 0\n"
    "    for _ in range(len(a)):\n"
    "        if a[i] == 0:\n"
    "            a.append(a.pop(i))\n"
    "            continue\n"
    "        i += 1\n"
    "    return a\n"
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
    return acl.oracle_move_zeroes(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle([0, 1, 0, 3, 12]) == [1, 3, 12, 0, 0]
    assert oracle([0, 0, 1]) == [1, 0, 0]
    assert oracle([1, 2]) == [1, 2]
    assert oracle([0]) == [0]
    assert oracle([]) == []


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([],),
        ([0],),
        ([1],),
        ([0, 0],),
        ([0, 0, 1],),
        ([False, 0, 1],),
        ([0.0, 1, False],),
        ([NAN, 0],),
        ([True, 0, 2],),
        ([2**70, 0],),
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
        args = ([0, 1, 0, 3, 12],)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("move_skip_decoy", ([0, 0, 1],)),
        ("move_swap_end_decoy", ([0, 1, 2],)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ([0] * (n // 2) + [1] * (n - n // 2),),
        ([1] * (n // 2) + [0] * (n - n // 2),),
        ([0, 1] * n,),
        ([0] * n,),
        (list(range(n)),),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), args) == ("ok", expected), (name, n)


def test_mixed_zero_spellings_keep_their_order():
    # swapping would give [1, 0, False]; the zeros must stay in the order they came
    args = ([False, 0, 1],)
    got = acl.run_safe(lib("move_two_pointer"), args)
    assert got[0] == "ok"
    assert [repr(x) for x in got[1]] == ["1", "False", "0"]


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
    for args in [([0, 1, 0, 3, 12],), ([],), ([0, 0, 1],)]:
        assert ns["squeeze"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ([0] * 4000 + [1] * 4000,)
    slow, fast = lib("move_pop_append"), lib("move_two_pointer")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
