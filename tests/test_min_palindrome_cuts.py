"""Tests for min_palindrome_cuts: fewest cuts into palindromic pieces."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "min_palindrome_cuts"
SOURCE_REC = (
    "def cuts(s):\n"
    "    def rec(i):\n"
    "        if s[i:] == s[i:][::-1]:\n"
    "            return 0\n"
    "        return 1 + min(rec(j) for j in range(i + 1, len(s)) if s[i:j] == s[i:j][::-1])\n"
    "    return rec(0) if s else 0\n"
)
SOURCE_DP = (
    "def cuts(s):\n"
    "    n = len(s)\n"
    "    if n == 0:\n"
    "        return 0\n"
    "    pal = [[False] * n for _ in range(n)]\n"
    "    cut = [0] * n\n"
    "    for i, c in enumerate(s):\n"
    "        best = i\n"
    "        for j in range(i + 1):\n"
    "            if c == s[j] and (i - j < 2 or pal[j + 1][i - 1]):\n"
    "                pal[j][i] = True\n"
    "                best = min(best, 0 if j == 0 else cut[j - 1] + 1)\n"
    "        cut[i] = best\n"
    "    return cut[-1]\n"
)
SOURCE_SLOW = (
    "def cuts(s):\n"
    "    n = len(s)\n"
    "    if n == 0:\n"
    "        return 0\n"
    "    cut = [0] * n\n"
    "    for i in range(n):\n"
    "        best = i\n"
    "        for j in range(i + 1):\n"
    "            a, b = j, i\n"
    "            while a < b and s[a] == s[b]:\n"
    "                a += 1\n"
    "                b -= 1\n"
    "            if a >= b:\n"
    "                best = min(best, 0 if j == 0 else cut[j - 1] + 1)\n"
    "        cut[i] = best\n"
    "    return cut[-1]\n"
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
    "s, expected",
    [
        ("", 0),
        ("a", 0),
        ("aa", 0),
        ("ab", 1),
        ("aba", 0),
        ("abba", 0),
        ("abc", 2),
        ("aab", 1),
        ("aabb", 1),
        ("racecar", 0),
        ("ababbbabbababa", 3),
        ("abca", 3),
    ],
)
def test_oracle_values_by_hand(s, expected):
    assert acl.oracle_min_palindrome_cuts(s) == expected


@pytest.mark.parametrize(
    "s, expected",
    [
        ("abcba", 0),
        ("aaaa", 0),
        ("abccbx", 2),  # abccb | x
        ("zyx", 2),
    ],
)
def test_edge_cases(s, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


def test_decoy_fails_on_its_counterexample():
    # cut between unequal neighbours: "abba" has two, but it is a palindrome
    assert lib("min_palindrome_cuts_split_decoy")("abba") == 2
    assert acl.oracle_min_palindrome_cuts("abba") == 0


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "cuts")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_dp_to_the_table_form(tmp_path):
    # the recursion surface is not used here: on "a" * n it returns at once
    # (the whole string is a palindrome), so no rewrite reads as faster
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SLOW, opts(rewrite=str(out)))
    dyn = next(f for f in report["functions"] if f["name"] == "cuts")["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library min_palindrome_cuts_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["cuts"]("abba") == 0
    assert namespace["cuts"]("aab") == 1


def test_growth_slow_costs_more_and_grows_faster():
    # worst(n) is "a" * n: the slow form rescans every candidate piece from
    # both ends (~n^3 line steps), the DP reads its table in O(1) (~n^2)
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("min_palindrome_cuts_slow"), spec, [50, 100, 200])
    fast = measure_growth(lib("min_palindrome_cuts_dp"), spec, [50, 100, 200])
    assert slow.costs[-1] > fast.costs[-1]
    assert slow.slope > fast.slope
