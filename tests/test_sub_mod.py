"""Tests for the sub_mod problem: remainder of n divided by a, for a >= 1 and n >= 0."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "sub_mod"
SURFACE = {
    "subtract": "def subMod(a, n):\n    while a <= n:\n        n -= a\n    return n\n",
}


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def reference(*args):
    # independent of the oracle and of the library (Rule 27)
    return args[1] % args[0]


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
@pytest.mark.parametrize(
    "args, expected", [((3, 10), 1), ((5, 5), 0), ((7, 3), 3), ((1, 9), 0), ((4, 0), 0)]
)
def test_oracle_values_by_hand(args, expected):
    assert acl.SPECS[SPEC].oracle(*args) == expected


def test_oracle_matches_the_independent_reference():
    ex, rd = acl.SPECS[SPEC]._exhaustive(), acl.SPECS[SPEC]._random(random.Random(7))
    for args in itertools.chain(ex, rd):
        assert acl.SPECS[SPEC].oracle(*args) == reference(*args), args


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize("args", [(1, 0), (1, 1), (2, 1), (9, 9), (10, 3), (7, 10**4), (1000, 999)])
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize(
    "decoy, args", [("sub_mod_strict_decoy", (1, 1)), ("sub_mod_swapped_decoy", (2, 5))]
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert lib(decoy)(*args) != reference(*args)


# -- adversarial: out-of-domain and non-int args keep the reference form -------
@pytest.mark.parametrize("args", [(3, -4), (2.0, 7.0), (True, 5), (3, None)])
def test_out_of_domain_matches_the_reference_form(args):
    slow = acl.run_safe(lib("sub_mod_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


class IntLike(int):
    def __sub__(self, other):  # a subclass may redefine arithmetic
        return int.__sub__(self, other) + 1


def test_int_subclass_keeps_the_reference_form():
    args = (IntLike(3), 10)
    expected = acl.run_safe(lib("sub_mod_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == expected, name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["subtract"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library sub_mod_builtin"
    namespace = namespace_of(out.read_text())
    for args in [(3, 10), (5, 5), (7, 3)]:
        assert namespace["subMod"](*args) == reference(*args), args


# -- growth: the fast form is not slower on a large input ---------------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("sub_mod_loop"), lib("sub_mod_builtin")
    big = (1, 300000)
    best_slow = best_fast = float("inf")
    for _ in range(3):
        t0 = time.perf_counter()
        expected = slow(*big)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        got = fast(*big)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert got == expected
    assert best_fast < best_slow
