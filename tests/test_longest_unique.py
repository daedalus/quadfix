"""Tests for the longest_unique problem: longest substring without a repeated character."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "longest_unique"
NAN = acl.NAN
SOURCE = (
    "def longest(s):\n"
    "    best = 0\n"
    "    for i in range(len(s)):\n"
    "        seen = set()\n"
    "        for j in range(i, len(s)):\n"
    "            if s[j] in seen:\n"
    "                break\n"
    "            seen.add(s[j])\n"
    "        best = max(best, len(seen))\n"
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
    return acl.oracle_longest_unique(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle("abcabcbb") == 3
    assert oracle("bbbbb") == 1
    assert oracle("pwwkew") == 3  # "wke", not the subsequence "pwke"
    assert oracle("") == 0
    assert oracle("abba") == 2


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ("",),
        ("a",),
        ("aa",),
        ("abba",),
        ("abcb",),
        ("abac",),
        ("a" * 50,),
        ("".join(chr(i) for i in range(300, 700)),),
        ("aA",),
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
        args = ("abcabcbb",)
        before = [list(a) if isinstance(a, list) else a for a in args]
        lib(name)(*args)
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("unique_left_back_decoy", ("abba",)),
        ("unique_restart_decoy", ("abac",)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ("a" * n,),
        ("ab" * (n // 2),),
        ("".join(chr(0x100 + i) for i in range(n)),),
        ("a" + "b" * n + "a",),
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
    for args in [("abcabcbb",), ("",), ("pwwkew",)]:
        assert ns["longest"](*[list(a) if isinstance(a, list) else a for a in args]) == oracle(
            *args
        )


def test_replacement_is_faster_on_a_long_input():
    args = ("".join(chr(0x100 + i) for i in range(1500)),)
    slow, fast = lib("unique_every_start"), lib("unique_sliding")
    t0 = time.perf_counter()
    expected = slow(*[list(a) if isinstance(a, list) else a for a in args])
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*[list(a) if isinstance(a, list) else a for a in args])
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
