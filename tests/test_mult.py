"""Tests for the mult problem: product x * y of an integer x and an integer y >= 0, by repeated addition."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl

SPEC = "mult"
SURFACE = {
    "repeat_add": "def mult(x, y):\n    z = 0\n    while y > 0:\n        z += x\n        y -= 1\n    return z\n",
    "for_range": "def mult(x, y):\n    total = 0\n    for _ in range(y):\n        total = total + x\n    return total\n",
    "quarter_square": "def mult(x, y):\n    return ((x + y) ** 2) // 4 - ((x - y) ** 2) // 4\n",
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
    return args[0] * max(args[1], 0)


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
    "args, expected", [((3, 4), 12), ((5, 0), 0), ((-2, 3), -6), ((0, 9), 0), ((7, 1), 7)]
)
def test_oracle_values_by_hand(args, expected):
    assert acl.SPECS[SPEC].oracle(*args) == expected


def test_oracle_matches_the_independent_reference():
    ex, rd = acl.SPECS[SPEC]._exhaustive(), acl.SPECS[SPEC]._random(random.Random(7))
    for args in itertools.chain(ex, rd):
        assert acl.SPECS[SPEC].oracle(*args) == reference(*args), args


# -- edge cases (Rule 29) -------------------------------------------------------
@pytest.mark.parametrize(
    "args", [(0, 0), (1, 1), (-1, 5), (5, 0), (123456789, 17), (3, -2), (-4, -4)]
)
def test_edge_cases_match_the_reference(args):
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == ("ok", reference(*args)), (name, args)


# -- quarter-square: exact on ints, not on floats ---------------------------
def test_quarter_square_is_exact_for_wide_ints():
    fast = lib("mult_quarter_square")
    for args in [
        (2**53 + 1, 1),
        (-(2**80), 7),
        (2**100 + 1, 3**40),
        (123456789, 987654321),
    ]:
        assert fast(*args) == reference(*args), args
        assert type(fast(*args)) is int, args


def test_quarter_square_float_division_loses_the_product():
    # why the impl uses //: / converts the squares to float and rounds
    a, b = 2**53 + 1, 1
    assert reference(a, b) == a * b  # control
    approx = ((a + b) ** 2) / 4 - ((a - b) ** 2) / 4
    assert approx != reference(a, b)
    assert lib("mult_quarter_square")(a, b) == reference(a, b)


def test_quarter_square_line_growth_is_constant():
    growth = acl.measure_growth(lib("mult_quarter_square"), acl.SPECS[SPEC], [50, 100, 200])
    assert growth.slope < 0.5


# -- falsification: each decoy is kept for a minimal counterexample ------------
@pytest.mark.parametrize(
    "decoy, args", [("mult_shift_first_decoy", (1, 1)), ("mult_short_loop_decoy", (2, 1))]
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert lib(decoy)(*args) != reference(*args)


# -- adversarial: out-of-domain and non-int args keep the reference form -------
@pytest.mark.parametrize("args", [("ab", 3), (2.5, 4), (True, 3), (3, 2.0), (None, 2)])
def test_out_of_domain_matches_the_reference_form(args):
    slow = acl.run_safe(lib("mult_repeat_add"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == slow, (name, args)


class IntLike(int):
    def __add__(self, other):  # a subclass may redefine arithmetic
        return int.__add__(self, other) + 1


def test_int_subclass_keeps_the_reference_form():
    args = (IntLike(3), 4)
    expected = acl.run_safe(lib("mult_repeat_add"), args)
    for name in impls(False):
        assert acl.run_safe(lib(name), args) == expected, name


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["repeat_add"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library mult_builtin"
    namespace = namespace_of(out.read_text())
    for args in [(3, 4), (-7, 9), (5, 0)]:
        assert namespace["mult"](*args) == reference(*args), args


# -- growth: the fast form is not slower on a large input ---------------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("mult_repeat_add"), lib("mult_builtin")
    big = (3, 200000)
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


# -- ranking: builtin and quarter squares tie at slope 0; noise must not pick squares --
CI_SLOPES = {
    "mult_builtin": 0.05,
    "mult_quarter_square": 0.0,
}  # squares just flatter, as on 3.11/3.13 CI


def test_regression_ranking_keeps_builtin_when_squares_time_flatter(monkeypatch):
    from quadfix import analysis

    def timed(fn, _model, _sizes):
        return {"slope": CI_SLOPES.get(fn.__name__, 1.0)}

    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})
    monkeypatch.setattr(analysis, "time_growth", timed)
    assert analysis.replacement_for(SPEC)[1] == "library mult_builtin"


def test_regression_ranking_control_builtin_flatter_wins(monkeypatch):
    # control: with builtin timed flatter, the plain minimum already picks it
    from quadfix import analysis

    def timed(fn, _model, _sizes):
        return {"slope": {"mult_builtin": 0.0, "mult_quarter_square": 0.05}.get(fn.__name__, 1.0)}

    monkeypatch.setattr(analysis, "_REPLACEMENTS", {})
    monkeypatch.setattr(analysis, "time_growth", timed)
    assert analysis.replacement_for(SPEC)[1] == "library mult_builtin"
