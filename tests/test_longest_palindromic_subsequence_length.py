"""Tests for longest_palindromic_subsequence_length: LPS length of a string."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "longest_palindromic_subsequence_length"
SOURCE_REC = (
    "def lps(s):\n"
    "    def rec(i, j):\n"
    "        if i > j:\n"
    "            return 0\n"
    "        if i == j:\n"
    "            return 1\n"
    "        if s[i] == s[j]:\n"
    "            return 2 + rec(i + 1, j - 1)\n"
    "        return max(rec(i + 1, j), rec(i, j - 1))\n"
    "    return rec(0, len(s) - 1)\n"
)
SOURCE_TAP = (
    "def lps(s):\n"
    "    rev = s[::-1]\n"
    "    n = len(s)\n"
    "    dp = [[0] * (n + 1) for _ in range(n + 1)]\n"
    "    for i in range(1, n + 1):\n"
    "        for j in range(1, n + 1):\n"
    "            if s[i - 1] == rev[j - 1]:\n"
    "                dp[i][j] = 1 + dp[i - 1][j - 1]\n"
    "            else:\n"
    "                dp[i][j] = max(dp[i - 1][j], dp[i][j - 1])\n"
    "    return dp[n][n]\n"
)
SURFACE = {"rec": SOURCE_REC, "tap": SOURCE_TAP}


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
    "s, expected",
    [
        ("", 0),
        ("a", 1),
        ("aa", 2),
        ("ab", 1),
        ("aab", 2),  # "aa"
        ("aba", 3),
        ("abba", 4),
        ("bbbab", 4),  # "bbbb"
        ("abc", 1),
        ("abca", 3),  # "aba"
        ("racecar", 7),
        ("bbabcbcab", 7),
    ],
)
def test_oracle_values_by_hand(s, expected):
    assert acl.oracle_longest_palindromic_subsequence_length(s) == expected


@pytest.mark.parametrize(
    "s, expected",
    [
        ("aaaa", 4),
        ("abcda", 3),  # "aba"
        ("zyx", 1),
        ("abccbx", 4),  # "bccb"; no length-5 palindromic subsequence exists
    ],
)
def test_edge_cases(s, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


def test_decoy_fails_on_its_counterexample():
    # longest palindromic substring of "bbbab" is "bbb" (3); "bbbb" is a subsequence
    assert lib("longest_palindromic_subsequence_substring_decoy")("bbbab") == 3
    assert acl.oracle_longest_palindromic_subsequence_length("bbbab") == 4


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "lps")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recursion_to_the_dp_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_REC, opts(rewrite=str(out)))
    dyn = next(f for f in report["functions"] if f["name"] == "lps")["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library longest_palindromic_subsequence_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["lps"]("bbbab") == 4
    assert namespace["lps"]("") == 0


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) is all-distinct characters capped at length 14: the
    # unmemoized recursion branches on every mismatched pair of ends, the
    # DP fills one cell per interval
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("longest_palindromic_subsequence_rec"), spec, [50, 100, 200])
    fast = measure_growth(lib("longest_palindromic_subsequence_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
