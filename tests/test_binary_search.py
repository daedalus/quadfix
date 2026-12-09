"""Tests for binary_search: first index of t in a sorted list, or -1."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "binary_search"
SOURCE_LINEAR = (
    "def find_first(a, t):\n"
    "    for i, v in enumerate(a):\n"
    "        if v == t:\n"
    "            return i\n"
    "    return -1\n"
)
SOURCE_BISECT = (
    "import bisect\n"
    "\n"
    "def find_first(a, t):\n"
    "    i = bisect.bisect_left(a, t)\n"
    "    if i < len(a) and a[i] == t:\n"
    "        return i\n"
    "    return -1\n"
)
SOURCE_MANUAL = (
    "def find_first(a, t):\n"
    "    lo = 0\n"
    "    hi = len(a) - 1\n"
    "    found = -1\n"
    "    while lo <= hi:\n"
    "        mid = (lo + hi) // 2\n"
    "        if a[mid] == t:\n"
    "            found = mid\n"
    "            hi = mid - 1\n"
    "        elif a[mid] < t:\n"
    "            lo = mid + 1\n"
    "        else:\n"
    "            hi = mid - 1\n"
    "    return found\n"
)
SURFACE = {
    "linear": SOURCE_LINEAR,
    "bisect": SOURCE_BISECT,
    "manual": SOURCE_MANUAL,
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
    "a, t, expected",
    [
        ([], 1, -1),
        ([5], 5, 0),
        ([5], 4, -1),
        ([1, 1], 1, 0),  # first occurrence, not the last
        ([0, 5, 7, 10, 15], 0, 0),
        ([0, 5, 7, 10, 15], 15, 4),
        ([0, 5, 7, 10, 15], 6, -1),
        ([1, 2, 4, 4, 4, 6, 7], 4, 2),
        ([-3, -1, 2], -1, 1),  # negative values
        ([1, 2, 3], 0, -1),  # below every element
        ([1, 2, 3], 9, -1),  # above every element
    ],
)
def test_oracle_values_by_hand(a, t, expected):
    assert acl.oracle_binary_search(a, t) == expected


# -- edge cases (Rule 29): empty, singleton, all equal, bool target ----------
@pytest.mark.parametrize(
    "a, t, expected",
    [
        ([], 0, -1),
        ([3], 3, 0),
        ([3], 2, -1),
        ([2, 2, 2], 2, 0),  # all equal: the first index wins
        ([0, 1, 2], True, 1),  # True == 1
        ([True, True], 1, 0),  # bool elements compare as 1
    ],
)
def test_edge_cases(a, t, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, t)) == ("ok", expected), (name, a, t)


# -- falsification: the last-occurrence decoy is kept for a counterexample ----
def test_decoy_fails_on_its_counterexample():
    # last-occurrence search on [1, 1] for 1 gives 1, the first index is 0
    assert lib("binary_search_last_decoy")([1, 1], 1) == 1
    assert acl.oracle_binary_search([1, 1], 1) == 0


def test_spec_cases_stay_in_domain():
    # every case list is sorted non-decreasing: the precondition of the spec
    ex, rd = acl.SPECS[SPEC].cases()
    for args, _expected in ex + rd:
        a = args[0]
        assert all(a[i] <= a[i + 1] for i in range(len(a) - 1))


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_linear_scan_to_the_binary_search(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_LINEAR, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library binary_search_log"
    namespace = namespace_of(out.read_text())
    assert namespace["find_first"]([1, 1, 2], 1) == 0
    assert namespace["find_first"]([], 1) == -1
    assert namespace["find_first"]([0, 5, 7, 10, 15], 6) == -1
    assert namespace["find_first"]([0, 5, 7, 10, 15], 15) == 4


# -- growth: linear scan is linear, binary search is logarithmic ------------------
def test_growth_slow_linear_fast_logarithmic():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("binary_search_linear"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("binary_search_log"), spec, [50, 100, 200, 400])
    assert slow.label == "~n"
    assert fast.label == "~1"
