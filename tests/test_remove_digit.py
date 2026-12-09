"""Tests for remove_digit: biggest number from deleting one digit of |n|."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import growth_label, measure_growth

SPEC = "remove_digit"
SOURCE_TRY_ALL = (
    "def best(num):\n"
    "    s = str(abs(num))\n"
    "    parts = [list(s) for _ in range(len(s))]\n"
    "    for i in range(len(s)):\n"
    "        parts[i].pop(i)\n"
    '    return max(int("".join(p)) for p in parts)\n'
)
SOURCE_DESCENT = (
    "def best(num):\n"
    "    s = str(abs(num))\n"
    "    i = 0\n"
    "    while i + 1 < len(s) and s[i] >= s[i + 1]:\n"
    "        i += 1\n"
    "    return int(s[:i] + s[i + 1:])\n"
)
SURFACE = {"try_all": SOURCE_TRY_ALL, "descent": SOURCE_DESCENT}


def lib(name):
    src = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == name)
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
        time_sizes=[250, 500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


@pytest.mark.parametrize(
    "n, expected",
    [
        (152, 52),
        (6385, 685),
        (-11, 1),
        (2222222, 222222),
        (10, 1),  # boundary: two digits, result is one digit
        (100, 10),  # leading-zero candidate "00" loses
        (101, 11),
        (123, 23),  # delete the first digit (first ascent)
        (321, 32),  # non-increasing: delete the last
        (112, 12),  # equal neighbours: the ascent is at index 1
        (1000, 100),
        (-152, 52),
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_remove_digit(n) == expected


@pytest.mark.parametrize(
    "n, expected",
    [
        (20, 2),
        (90, 9),
        (111, 11),
        (-99, 9),
        (909, 99),
    ],
)
def test_edge_cases(n, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), (name, n)


def test_decoy_fails_on_its_counterexample():
    # always delete the last digit: 152 -> 15, not 52
    assert lib("remove_digit_last_decoy")(152) == 15
    assert acl.oracle_remove_digit(152) == 52


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "best")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_try_all_to_the_descent_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_TRY_ALL, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library remove_digit_descent"
    namespace = namespace_of(out.read_text())
    assert namespace["best"](152) == 52
    assert namespace["best"](6385) == 685
    assert namespace["best"](-11) == 1


def test_growth_slow_quadratic_on_the_clock_fast_linear():
    spec = acl.SPECS[SPEC]
    timed = acl.time_growth(lib("remove_digit_try_all"), spec.worst, [200, 400, 800, 1600])
    assert growth_label(timed["slope"]) == "~n^2"
    fast = measure_growth(lib("remove_digit_descent"), spec, [50, 100, 200, 400])
    assert fast.label == "~n"
