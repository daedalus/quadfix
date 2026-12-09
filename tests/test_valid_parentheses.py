"""Tests for the valid_parentheses problem: is a string of brackets properly nested."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "valid_parentheses"
NAN = acl.NAN
SOURCE = (
    "def balanced(s):\n"
    '    while "()" in s or "[]" in s or "{}" in s:\n'
    '        s = s.replace("()", "").replace("[]", "").replace("{}", "")\n'
    '    return s == ""\n'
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
    return acl.oracle_valid_parentheses(*[list(a) if isinstance(a, list) else a for a in args])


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
    assert oracle("()[]{}") is True
    assert oracle("{[]}") is True
    assert oracle("(]") is False
    assert oracle("([)]") is False  # closed in the wrong order
    assert oracle("") is True
    assert oracle("(") is False


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ("",),
        ("(",),
        (")",),
        (")(",),
        ("([)]",),
        ("{[()]}",),
        ("(((())))",),
        ("()()()",),
        ("[(])",),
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
        args = ("([{}])",)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("paren_count_decoy", (")(",)),
        ("paren_no_final_decoy", ("(",)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ("(" * n + ")" * n,),
        ("()" * n,),
        ("[(" * n + ")]" * n,),
        ("(" * n + "]" * n,),
        ("(" * n,),
        (")" * n,),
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
    for args in [("()[]{}",), ("",), ("([)]",)]:
        assert ns["balanced"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ("(" * 3000 + ")" * 3000,)
    slow, fast = lib("paren_reduce"), lib("paren_stack")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
