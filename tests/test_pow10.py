"""Tests for the pow10 problem: x * 10^(p - 1) for p >= 1, x for p <= 1."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "pow10"
SURFACE = {
    "shift": "def pow10(x, p):\n    for _ in range(1, p):\n        x = (x << 3) + (x << 1)\n    return x\n",
    "times_ten": "def pow10(x, p):\n    for _ in range(1, p):\n        x = x * 10\n    return x\n",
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
    return args[0] * 10 ** (args[1] - 1) if args[1] > 1 else args[0]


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
    "args, expected", [((7, 3), 700), ((1, 1), 1), ((5, 0), 5), ((12, 2), 120), ((3, -4), 3)]
)
def test_oracle_values_by_hand(args, expected):
    assert acl.SPECS[SPEC].oracle(*args) == expected


def test_oracle_matches_the_independent_reference():
    ex, rd = acl.SPECS[SPEC]._exhaustive(), acl.SPECS[SPEC]._random(random.Random(7))
    for args in itertools.chain(ex, rd):
        assert acl.SPECS[SPEC].oracle(*args) == reference(*args), args


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize(
    "args", [(0, 5), (1, 1), (1, 2), (-5, 3), (10, 0), (123456789, 12), (1, 40)]
)
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize(
    "decoy, args", [("pow10_off_by_one_decoy", (1, 2)), ("pow10_no_guard_decoy", (1, 0))]
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert lib(decoy)(*args) != reference(*args)


# -- adversarial: out-of-domain and non-int args keep the reference form -------
@pytest.mark.parametrize("args", [(2.5, 3), (7, 3.0), (True, 3), (None, 3), (7, None)])
def test_out_of_domain_matches_the_reference_form(args):
    slow = acl.run_safe(lib("pow10_shift_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


class IntLike(int):
    def __lshift__(self, other):  # a subclass may redefine arithmetic
        return int.__lshift__(self, other) + 1


def test_int_subclass_keeps_the_reference_form():
    args = (IntLike(7), 3)
    expected = acl.run_safe(lib("pow10_shift_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == expected, name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["shift"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library pow10_pow"
    namespace = namespace_of(out.read_text())
    for args in [(7, 3), (1, 1), (5, 0), (12, 8)]:
        assert namespace["pow10"](*args) == reference(*args), args


# -- growth: the fast form is not slower on a large input ---------------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("pow10_shift_loop"), lib("pow10_pow")
    big = (7, 20000)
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
