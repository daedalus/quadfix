"""Tests for the mulmod problem: a * b mod m for an integer a, b >= 0 and m >= 1."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "mulmod"
SURFACE = {
    "loop": (
        "def mulmod(a, b, m):\n    r = 0\n    while b > 0:\n        r = (r + a) % m\n        b -= 1\n"
        "    return r\n"
    ),
    "for_range": (
        "def mulmod(a, b, m):\n    r = 0\n    for _ in range(b):\n        r = (r + a) % m\n    return r\n"
    ),
    "recursive": (
        "def mulmod(a, b, m):\n    if b == 0:\n        return 0\n    if b == 1:\n        return a % m\n"
        "    if b & 1 == 0:\n        return mulmod((a << 1) % m, b >> 1, m)\n"
        "    return (a + mulmod(a, b - 1, m)) % m\n"
    ),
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


def reference(a, b, m):
    # independent of the oracle and of the library (Rule 27)
    return a * b % m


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
    "args, expected",
    [((3, 4, 5), 2), ((7, 0, 5), 0), ((9, 3, 1), 0), ((-3, 2, 5), 4), ((10**6, 7, 13), 7)],
)
def test_oracle_values_by_hand(args, expected):
    assert acl.SPECS[SPEC].oracle(*args) == expected


def test_oracle_matches_the_independent_reference():
    ex, rd = acl.SPECS[SPEC]._exhaustive(), acl.SPECS[SPEC]._random(random.Random(7))
    for args in itertools.chain(ex, rd):
        assert acl.SPECS[SPEC].oracle(*args) == reference(*args), args


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [(0, 0, 1), (0, 5, 7), (-3, 3, 5), (5, 0, 1), (7, 1, 2), (123, 200, 13), (-1, 7, 2), (4, 1, 5)],
)
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize(
    "decoy, args",
    [("mulmod_unreduced_sum_decoy", (2, 3, 3)), ("mulmod_shift_first_decoy", (1, 1, 5))],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert lib(decoy)(*args) != reference(*args)


# -- adversarial: out-of-domain and non-int args keep the reference form -------
@pytest.mark.parametrize(
    "args", [(2, -1, 5), (2, 3, 0), (2, 0, 0), (2.0, 3, 5), (True, 3, 5), (2, 3, None), (2, 3, -5)]
)
def test_out_of_domain_matches_the_reference_form(args):
    slow = acl.run_safe(lib("mulmod_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


class IntLike(int):
    def __add__(self, other):  # a subclass may redefine arithmetic
        return int.__add__(self, other) + 1


def test_int_subclass_keeps_the_reference_form():
    args = (IntLike(2), 5, 7)
    expected = acl.run_safe(lib("mulmod_loop"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == expected, name


def test_wide_ints_are_exact():
    args = (2**200 + 12345, 2**130 + 99, 2**61 - 1)
    for name in ("mulmod_double_add", "mulmod_builtin"):
        assert lib(name)(*args) == reference(*args), name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["loop"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library mulmod_builtin"
    namespace = namespace_of(out.read_text())
    for args in [(3, 4, 5), (123, 200, 13), (2, 0, 1)]:
        assert namespace["mulmod"](*args) == reference(*args), args


# -- growth: the fast forms are not slower on a large input ---------------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow = lib("mulmod_loop")
    big = (3, 100000, 1000003)
    for fast_name in ("mulmod_double_add", "mulmod_builtin"):
        fast = lib(fast_name)
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(*big)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(*big)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow, fast_name
