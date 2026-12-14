"""Tests for multi_pattern_search: every occurrence of every distinct pattern."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "multi_pattern_search"
SURFACE = {
    # every distinct pattern scanned at every position: the classic double loop
    "scan": (
        "def search(s, words):\n    out = []\n    uniq = set(words)\n"
        "    for w in uniq:\n"
        "        for i in range(len(s) - len(w) + 1):\n"
        "            if s[i : i + len(w)] == w:\n                out.append((i, w))\n"
        "    out.sort()\n    return out\n"
    ),
    # the scan lives in str.find (C): the Python level pays per pattern and
    # per hit, so the measured line growth stays ~n
    "find_loop": (
        "def search(s, words):\n    out = []\n    uniq = set(words)\n"
        "    for w in uniq:\n        pos = s.find(w)\n"
        "        while pos != -1:\n            out.append((pos, w))\n"
        "            pos = s.find(w, pos + 1)\n    out.sort()\n    return out\n"
    ),
}


def reference(s, words):
    # independent of the oracle and of the library (Rule 27): each position
    # asked whether each distinct pattern starts there, by startswith
    out = []
    for i in range(len(s)):
        for w in set(words):
            if s.startswith(w, i):
                out.append((i, w))
    return sorted(out)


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


def test_oracle_matches_the_independent_reference():
    spec = acl.SPECS[SPEC]
    for args in itertools.chain(spec._exhaustive(), spec._random(random.Random(7))):
        assert spec.oracle(*acl.copy_args(args)) == reference(*acl.copy_args(args)), args


@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "s, words, expected",
    [
        ("", [], []),
        ("", ["a"], []),
        ("a", ["a"], [(0, "a")]),
        ("abcbabc", ["abc", "b"], [(0, "abc"), (1, "b"), (3, "b"), (4, "abc"), (5, "b")]),
        ("aaa", ["aa"], [(0, "aa"), (1, "aa")]),  # the occurrences overlap
        ("aaa", ["a", "aa"], [(0, "a"), (0, "aa"), (1, "a"), (1, "aa"), (2, "a")]),
        ("abc", ["abcde"], []),  # the pattern is longer than the text
        ("aXbXc", ["X"], [(1, "X"), (3, "X")]),
        # duplicates in the list are one pattern: reported once per occurrence
        ("aba", ["a", "a"], [(0, "a"), (2, "a")]),
    ],
)
def test_oracle_values_by_hand(s, words, expected):
    assert acl.SPECS[SPEC].oracle(s, words) == expected


# -- edge cases (Rule 29): empty text, empty list, overlaps, duplicates -------
@pytest.mark.parametrize(
    "s, words",
    [
        ("", []),
        ("", ["a", "aa"]),
        ("a", []),
        ("aaaa", ["aa"]),
        ("abab", ["ab", "ba"]),
        ("aXbXc", ["X", "XY"]),
        ("abc", ["abc", "abc"]),
        ("\u00e9\u00e9", ["\u00e9"]),
    ],
)
def test_edge_cases_match_the_reference(s, words):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s, words)) == ("ok", reference(s, words)), (name, s, words)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_misses_the_overlapping_occurrence():
    # after the hit at 0 the scan resumes at 0 + len("aa") = 2, so the
    # overlapping occurrence at 1 is never seen
    assert lib("multi_pattern_skip_decoy")("aaa", ["aa"]) == [(0, "aa")]
    assert reference("aaa", ["aa"]) == [(0, "aa"), (1, "aa")]


# -- adversarial: long texts and pattern lists agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_inputs_match_the_reference(seed):
    rng = random.Random(seed)
    pool = ["a", "b", "ab", "ba", "aab", "abb", "aa", "bb"]
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        words = [rng.choice(pool) for _ in range(rng.randint(0, 5))]
        assert lib("multi_pattern_aho")(s, words) == reference(s, words), (s, words)


def test_many_distinct_patterns_match_the_reference():
    # the trie holds hundreds of nodes: every absent pattern must stay absent
    rng = random.Random(11)
    s = "".join(rng.choice("ab") for _ in range(80))
    words = [chr(0x400 + j) + rng.choice("ab") for j in range(200)]
    words += ["ab", "ba", "aab"]
    assert lib("multi_pattern_aho")(s, words) == reference(s, words)


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_scan_form(tmp_path):
    # the double loop is visible to the line counter (~n * patterns), so it
    # is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["scan"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library multi_pattern_aho"
    namespace = namespace_of(out.read_text())
    for s, words in [("abcbabc", ["abc", "b"]), ("aaa", ["aa"]), ("", ["a"]), ("aba", ["a", "a"])]:
        assert namespace["search"](s, words) == reference(s, words), (s, words)


def test_find_loop_form_is_not_rewritten():
    # the find form's scan hides in C builtins: its measured line growth stays
    # ~n (per pattern and per hit only), so the rewrite gate holds it back
    # instead of shipping a slower-at-these-sizes automaton
    report = acl.analyze_program("t.py", SURFACE["find_loop"], opts())
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["growth"]["label"] == "~n"
    assert dyn.get("rewrite_skipped") == "replacement is not measurably faster"


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("multi_pattern_scan"), lib("multi_pattern_aho")
    # many distinct absent patterns: the scan pays positions x patterns, the
    # automaton one trie plus one pass
    cases = [
        ("a" * 1200, [chr(0x400 + j) for j in range(800)]),
        ("ab" * 600, [chr(0x400 + j) + "c" for j in range(600)]),
    ]
    for s, words in cases:
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(s, words)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(s, words)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(lib("multi_pattern_aho"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
