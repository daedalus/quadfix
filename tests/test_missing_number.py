"""Tests for missing_number: the one value of 0..len(a) absent from a."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import growth_label, measure_growth

SPEC = "missing_number"
SOURCE_SCAN = (
    "def find_missing(a):\n"
    "    for x in range(len(a) + 1):\n"
    "        if x not in a:\n"
    "            return x\n"
)
SOURCE_SUM = "def find_missing(a):\n    n = len(a)\n    return n * (n + 1) // 2 - sum(a)\n"
SOURCE_XOR = (
    "def find_missing(a):\n"
    "    result = len(a)\n"
    "    for i, v in enumerate(a):\n"
    "        result ^= i ^ v\n"
    "    return result\n"
)
SURFACE = {
    "scan": SOURCE_SCAN,
    "sum": SOURCE_SUM,
    "xor": SOURCE_XOR,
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
    "a, expected",
    [
        ([], 0),  # the range 0..0 holds only 0
        ([0], 1),
        ([1], 0),
        ([0, 1, 3, 4], 2),
        ([4, 3, 1, 0], 2),  # order does not matter
        ([0, 2], 1),
        ([1, 2, 3], 0),  # missing at the start
        ([0, 1, 2], 3),  # missing at the end
        ([2, 0, 1, 4, 5, 6], 3),
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.oracle_missing_number(a) == expected


# -- edge cases (Rule 29): empty, singleton, bool element ---------------------
@pytest.mark.parametrize(
    "a, expected",
    [
        ([], 0),
        ([0], 1),
        ([1], 0),
        ([True], 0),  # True == 1: the missing value is 0
        ([False], 1),  # False == 0: the missing value is 1
    ],
)
def test_edge_cases(a, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", expected), (name, a)


# -- falsification: the wrong-max decoy is kept for a counterexample -----------
def test_decoy_fails_on_its_counterexample():
    # top of the range taken as len(a) - 1: [0, 2] gives 1 - 2 = -1, not 1
    assert lib("missing_number_wrong_max_decoy")([0, 2]) == -1
    assert acl.oracle_missing_number([0, 2]) == 1


def test_spec_cases_stay_in_domain():
    # every case is a permutation of 0..len(a) with the expected value missing
    ex, rd = acl.SPECS[SPEC].cases()
    for args, expected in ex + rd:
        a = args[0]
        assert sorted(a) == [x for x in range(len(a) + 1) if x != expected]


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_the_xor_fold(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library missing_number_xor"
    namespace = namespace_of(out.read_text())
    assert namespace["find_missing"]([0, 1, 3, 4]) == 2
    assert namespace["find_missing"]([]) == 0
    assert namespace["find_missing"]([1]) == 0
    assert namespace["find_missing"]([0, 1, 2]) == 3


# -- growth: the C-speed `in` scan is quadratic on the clock, xor is linear -----
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    timed = acl.time_growth(lib("missing_number_scan"), spec.worst, [1000, 2000, 4000, 8000])
    assert growth_label(timed["slope"]) == "~n^2"
    fast = measure_growth(lib("missing_number_xor"), spec, [50, 100, 200, 400])
    assert fast.label == "~n"
