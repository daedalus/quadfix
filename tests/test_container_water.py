"""Tests for the container_water problem: largest container between two bars."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "container_water"
NAN = acl.NAN
SOURCE = (
    "def area(h):\n"
    "    best = 0\n"
    "    for i in range(len(h)):\n"
    "        for j in range(i + 1, len(h)):\n"
    "            a = min(h[i], h[j]) * (j - i)\n"
    "            if a > best:\n"
    "                best = a\n"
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
    return acl.oracle_container_water(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle([1, 8, 6, 2, 5, 4, 8, 3, 7]) == 49
    assert oracle([1, 1]) == 1
    assert oracle([]) == 0
    assert oracle([9]) == 0
    assert oracle([0, 1, 1]) == 1


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([],),
        ([5],),
        ([0, 0],),
        ([3, 3, 3],),
        ([1, 2, 3],),
        ([3, 2, 1],),
        ([True, True],),
        ([2**70, 2**70],),
        ([1.5, 2.5],),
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
        args = ([1, 8, 6, 2, 5],)
        before = [list(a) if isinstance(a, list) else a for a in args]
        lib(name)(*args)
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("container_move_taller_decoy", ([0, 1, 1],)),
        ("container_width_decoy", ([1, 1],)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        (list(range(n)),),
        (list(range(n, 0, -1)),),
        ([1] * n,),
        ([0] * n,),
        ([n] + [0] * (n - 2) + [n],),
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
    for args in [([1, 8, 6, 2, 5, 4, 8, 3, 7],), ([],), ([1, 1],)]:
        assert ns["area"](*[list(a) if isinstance(a, list) else a for a in args]) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = (list(range(1500)),)
    slow, fast = lib("container_all_pairs"), lib("container_two_pointer")
    t0 = time.perf_counter()
    expected = slow(*[list(a) if isinstance(a, list) else a for a in args])
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*[list(a) if isinstance(a, list) else a for a in args])
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
