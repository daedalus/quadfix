"""Tests for the prime_factors problem: prime factors of n >= 2 in ascending order, with multiplicity."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "prime_factors"
SURFACE = {
    "scan": (
        "def factor(n):\n    factors = []\n    for i in range(2, n):\n        while n % i == 0:\n"
        "            n = n // i\n            factors.append(i)\n    if not factors:\n        factors = [n]\n    return factors\n"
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


def reference(*args):
    # independent of the oracle and of the library (Rule 27)
    n = args[0]
    out, d = [], 2
    while n > 1:
        if n % d == 0:
            out.append(d)
            n //= d
        else:
            d += 1
    return out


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
    [
        ((12,), [2, 2, 3]),
        ((13,), [13]),
        ((2,), [2]),
        ((4,), [2, 2]),
        ((30,), [2, 3, 5]),
        ((49,), [7, 7]),
    ],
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
    [
        (2,),
        (3,),
        (4,),
        (5,),
        (6,),
        (8,),
        (9,),
        (25,),
        (97,),
        (1024,),
        (2 * 3 * 5 * 7 * 11 * 13,),
        (10007,),
    ],
)
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize(
    "decoy, args", [("prime_factors_no_rest_decoy", (6,)), ("prime_factors_strict_decoy", (4,))]
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert lib(decoy)(*args) != reference(*args)


# -- adversarial: out-of-domain and non-int args keep the reference form -------
@pytest.mark.parametrize("args", [(1,), (0,), (-6,), (6.0,), (True,)])
def test_out_of_domain_matches_the_reference_form(args):
    slow = acl.run_safe(lib("prime_factors_scan"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


class IntLike(int):
    def __mod__(self, other):  # a subclass may redefine arithmetic
        return int.__mod__(self, other) + 1


def test_int_subclass_keeps_the_reference_form():
    args = (IntLike(12),)
    expected = acl.run_safe(lib("prime_factors_scan"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == expected, name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["scan"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library prime_factors_sqrt"
    namespace = namespace_of(out.read_text())
    for args in [(12,), (13,), (360,), (4,)]:
        assert namespace["factor"](*args) == reference(*args), args


# -- growth: the fast form is not slower on a large input ---------------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("prime_factors_scan"), lib("prime_factors_sqrt")
    big = (200003,)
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
