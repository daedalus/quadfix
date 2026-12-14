"""Tests for longest_repeating_substring: the longest substring occurring twice."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "longest_repeating_substring"
SURFACE = {
    # every substring hashed, a second sighting is a repeat
    "hash_all": (
        "def repeat(s):\n    seen = set()\n    best = ''\n"
        "    for i in range(len(s)):\n        for k in range(1, len(s) - i + 1):\n"
        "            sub = s[i:i + k]\n            if sub in seen:\n"
        "                if len(sub) > len(best) or (len(sub) == len(best) and sub < best):\n"
        "                    best = sub\n            else:\n                seen.add(sub)\n"
        "    return best\n"
    ),
    # every start checked for a second (possibly overlapping) occurrence
    "find_repeat": (
        "def repeat(s):\n    best = ''\n    for i in range(len(s)):\n"
        "        for k in range(1, len(s) - i + 1):\n"
        "            sub = s[i:i + k]\n"
        "            if s.find(sub, i + 1) != -1 and (\n"
        "                len(sub) > len(best) or (len(sub) == len(best) and sub < best)):\n"
        "                best = sub\n    return best\n"
    ),
}


def reference(s):
    # independent of the oracle and of the library (Rule 27): every pair of
    # starts compared by hand, no find, no hash
    best = ""
    for i in range(len(s)):
        for k in range(1, len(s) - i + 1):
            sub = s[i : i + k]
            for j in range(i + 1, len(s) - k + 1):
                if s[j : j + k] == sub and (
                    len(sub) > len(best) or (len(sub) == len(best) and sub < best)
                ):
                    best = sub
    return best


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
    "s, expected",
    [
        ("banana", "ana"),
        ("aa", "a"),
        ("", ""),
        ("a", ""),
        ("abab", "ab"),
        ("aaaa", "aaa"),
        ("ababa", "aba"),
        ("abcd", ""),
    ],
)
def test_oracle_values_by_hand(s, expected):
    assert acl.SPECS[SPEC].oracle(s) == expected


# -- edge cases (Rule 29): empty, one character, all equal, periodic ----------
@pytest.mark.parametrize("s", ["", "a", "aaaa", "abab", "baba", "abaaba", "zyx", "aab", "\u00e9a"])
def test_edge_cases_match_the_reference(s):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", reference(s)), (name, s)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_fails_on_aaa():
    # occurrences may overlap: "aa" lives at 0 and 1 of "aaa"
    assert lib("longest_repeating_nonoverlap_decoy")("aaa") == "a"
    assert reference("aaa") == "aa"


# -- adversarial: long and periodic strings agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        assert lib("longest_repeating_sa_lcp")(s) == reference(s), s


def test_ties_pick_the_lexicographically_smallest():
    # two distinct longest repeats: the smaller substring wins
    for s in ("ababa", "babab", "ababbaba", "baabaaba"):
        got = lib("longest_repeating_sa_lcp")(s)
        assert got == reference(s), (s, got, reference(s))


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_hash_all_form(tmp_path):
    # the hash form's O(n^2) substring loop is visible to the line counter
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["hash_all"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library longest_repeating_sa_lcp"
    namespace = namespace_of(out.read_text())
    for s in ["banana", "aa", "", "abab", "abaaba"]:
        assert namespace["repeat"](s) == reference(s), s


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("longest_repeating_hash"), lib("longest_repeating_sa_lcp")
    for s in ("a" * 800, "ab" * 400):
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(s)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(s)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(lib("longest_repeating_sa_lcp"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
