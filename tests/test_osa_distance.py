"""Tests for osa_distance: optimal string alignment distance."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "osa_distance"
SOURCE_REC = (
    "def dist(a, b):\n"
    "    def rec(i, j):\n"
    "        if i == 0:\n"
    "            return j\n"
    "        if j == 0:\n"
    "            return i\n"
    "        cost = 0 if a[i - 1] == b[j - 1] else 1\n"
    "        best = min(rec(i - 1, j) + 1, rec(i, j - 1) + 1, rec(i - 1, j - 1) + cost)\n"
    "        if i > 1 and j > 1 and a[i - 1] == b[j - 2] and a[i - 2] == b[j - 1]:\n"
    "            best = min(best, rec(i - 2, j - 2) + 1)\n"
    "        return best\n"
    "    return rec(len(a), len(b))\n"
)
SOURCE_DP = (
    "def dist(a, b):\n"
    "    m, n = len(a), len(b)\n"
    "    d = [[0] * (n + 1) for _ in range(m + 1)]\n"
    "    for i in range(m + 1):\n"
    "        d[i][0] = i\n"
    "    for j in range(n + 1):\n"
    "        d[0][j] = j\n"
    "    for i in range(1, m + 1):\n"
    "        for j in range(1, n + 1):\n"
    "            cost = 0 if a[i - 1] == b[j - 1] else 1\n"
    "            d[i][j] = min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + cost)\n"
    "            if i > 1 and j > 1 and a[i - 1] == b[j - 2] and a[i - 2] == b[j - 1]:\n"
    "                d[i][j] = min(d[i][j], d[i - 2][j - 2] + 1)\n"
    "    return d[m][n]\n"
)
SURFACE = {"rec": SOURCE_REC, "dp": SOURCE_DP}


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
        time_sizes=[500, 1000, 2000, 4000],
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
    "a, b, expected",
    [
        ("ab", "ba", 1),  # adjacent transposition
        ("abc", "acb", 1),  # transposition of the last pair
        ("CA", "ABC", 3),  # OSA 3 (true Damerau-Levenshtein would be 2)
        ("kitten", "sitting", 3),
        ("cat", "cut", 1),
        ("book", "back", 2),
        ("hello", "world", 4),
        ("", "", 0),
        ("abc", "abc", 0),
        ("aab", "baa", 2),
    ],
)
def test_oracle_values_by_hand(a, b, expected):
    assert acl.oracle_osa_distance(a, b) == expected


@pytest.mark.parametrize(
    "a, b, expected",
    [
        ("", "abc", 3),
        ("abc", "", 3),
        ("a", "b", 1),
        ("aa", "aa", 0),
        ("abcd", "badc", 2),  # two disjoint transpositions
    ],
)
def test_edge_cases(a, b, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, b)) == ("ok", expected), (name, a, b)


def test_decoy_fails_on_its_counterexample():
    # plain Levenshtein: a transposition costs two substitutions
    assert lib("osa_distance_lev_decoy")("ab", "ba") == 2
    assert acl.oracle_osa_distance("ab", "ba") == 1


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "dist")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_dp_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_REC, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library osa_distance_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["dist"]("ab", "ba") == 1
    assert namespace["dist"]("kitten", "sitting") == 3


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) is ("a"*n, "ab"): the recursion explores every lattice path
    # (~n^2 calls with a 2-char target), the DP fills n x 2 cells (linear)
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("osa_distance_rec"), spec, [50, 100, 200])
    fast = measure_growth(lib("osa_distance_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
