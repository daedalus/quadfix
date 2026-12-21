"""Tests for continued_fraction: one Euclidean walk instead of prepending quotients."""

from __future__ import annotations

import argparse
from fractions import Fraction

import pytest

import quadfix.acl as acl

SPEC = "continued_fraction"
SURFACE = (
    "def cf(x, y):\n"
    "    q, r = divmod(x, y)\n"
    "    if r == 0:\n"
    "        return [q]\n"
    "    qs = cf(y, r)\n"
    "    qs.insert(0, q)\n"
    "    return qs\n"
)


def reference(x, y):
    """The expansion read off the exact fraction, independent of the oracle (Rule 27)."""
    f = Fraction(x, y)
    out = []
    while f.denominator != 1:
        q = f.numerator // f.denominator
        out.append(q)
        f = 1 / (f - q)
    out.append(f.numerator)
    return out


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
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    (415, 93, [4, 2, 6, 7]),  # 415 = 4*93 + 43; 93 = 2*43 + 7; 43 = 6*7 + 1; 7 = 7*1
    (21, 13, [1, 1, 1, 1, 1, 2]),  # consecutive Fibonacci: the longest expansion
    (3, 1, [3]),
    (0, 5, [0]),
    (5, 5, [1]),
    (-7, 3, [-3, 1, 2]),  # floor division: -7 = -3*3 + 2
    (7, -3, [-3, 1, 2]),  # 7 = -3*-3 + -2
    (-1, 2, [-1, 2]),  # -1 = -1*2 + 1
]


@pytest.mark.parametrize("x, y, want", HAND)
def test_values_by_hand(x, y, want):
    assert acl.SPECS[SPEC].oracle(x, y) == want
    assert reference(x, y) == want
    assert lib("cf_append")(x, y) == want


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        (0, 1),
        (0, -1),
        (1, 1),
        (1, -1),
        (-1, 1),
        (-1, -1),
        (True, 2),  # 1 == True
        (10**18, 10**9 + 7),
        (10**9 + 7, 10**18),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = acl.SPECS[SPEC].oracle(*acl.copy_args(args))
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoys_fail_on_their_counterexample():
    # the final quotient is never appended
    assert lib("cf_drop_last_decoy")(3, 1) == []
    assert acl.SPECS[SPEC].oracle(3, 1) == [3]
    # truncation toward zero instead of floor
    assert lib("cf_trunc_decoy")(-1, 2) == [0, -2]
    assert acl.SPECS[SPEC].oracle(-1, 2) == [-1, 2]


# -- wiring: --run identifies it, but the prepend cost is not seen in lines --
def test_run_identifies_but_withholds_an_unmeasured_rewrite(tmp_path):
    # the insert(0) moves hide behind the Euclidean division, so the measured
    # slopes tie and quadfix must not apply a rewrite it measured as no faster
    # (Rule 33)
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library cf_append"
    assert dyn["rewrite_skipped"] == "replacement is not measurably faster"
