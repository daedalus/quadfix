"""Tests for h_index: max h with at least h papers having >= h citations."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "h_index"
SOURCE_SCAN = (
    "def h_of(a):\n"
    "    n = len(a)\n"
    "    best = 0\n"
    "    for h in range(n + 1):\n"
    "        cnt = 0\n"
    "        for c in a:\n"
    "            if c >= h:\n"
    "                cnt += 1\n"
    "        if cnt >= h:\n"
    "            best = h\n"
    "    return best\n"
)
SOURCE_SORTED = (
    "def h_of(a):\n"
    "    b = sorted(a)\n"
    "    n = len(b)\n"
    "    for i in range(n):\n"
    "        if b[n - 1 - i] <= i:\n"
    "            return i\n"
    "    return n\n"
)
SOURCE_COUNTING = (
    "def h_of(a):\n"
    "    n = len(a)\n"
    "    counts = [0] * (n + 1)\n"
    "    for c in a:\n"
    "        counts[c if c < n else n] += 1\n"
    "    total = 0\n"
    "    h = n\n"
    "    while h > 0:\n"
    "        total += counts[h]\n"
    "        if total >= h:\n"
    "            return h\n"
    "        h -= 1\n"
    "    return 0\n"
)
SURFACE = {
    "scan": SOURCE_SCAN,
    "sorted": SOURCE_SORTED,
    "counting": SOURCE_COUNTING,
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
        ([], 0),
        ([0, 0], 0),
        ([1, 1], 1),
        ([1, 3, 1], 1),
        ([1, 2, 3], 2),
        ([3, 0, 6, 1, 5], 3),
        ([100], 1),
        ([4, 4, 4, 4], 4),
        ([10, 10, 0], 2),
    ],
)
def test_oracle_values_by_hand(a, expected):
    assert acl.oracle_h_index(a) == expected


# -- edge cases (Rule 29): empty, zeros, all equal, bools ---------------------
@pytest.mark.parametrize(
    "a, expected",
    [
        ([], 0),
        ([0], 0),
        ([7], 1),
        ([2, 2, 2], 2),  # all equal
        ([True, True], 1),  # True == 1
        ([5, 1], 1),
    ],
)
def test_edge_cases(a, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a,)) == ("ok", expected), (name, a)


# -- falsification: the strict-scan decoy is kept -------------------------------
def test_decoy_fails_on_its_counterexample():
    # strict `<` never fires on [1, 1]: falls through to len, 2, not 1
    assert lib("h_index_strict_decoy")([1, 1]) == 2
    assert acl.oracle_h_index([1, 1]) == 1


# -- wiring: --run identifies every user form ------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "h_of")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_the_sorted_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library h_index_sorted"
    namespace = namespace_of(out.read_text())
    assert namespace["h_of"]([3, 0, 6, 1, 5]) == 3
    assert namespace["h_of"]([1, 1]) == 1
    assert namespace["h_of"]([]) == 0


# -- growth: candidate-by-scan is quadratic, sort + scan is linear ---------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("h_index_scan"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("h_index_sorted"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
