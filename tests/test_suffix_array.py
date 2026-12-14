"""Tests for suffix_array: start indices of the suffixes of s in lexicographic order."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "suffix_array"
SURFACE = {
    # one slice per suffix: the comparison cost hides in C, so the measured line
    # growth stays ~n and the rewrite gate honestly leaves this form alone
    "sort_slice": ("def order(s):\n    return sorted(range(len(s)), key=lambda i: s[i:])\n"),
    # every suffix inserted at its place, one comparison per walk step: the
    # O(n^2) walk is visible to the line counter
    "insertion_slice": (
        "def order(s):\n    sa = []\n    for i in range(len(s)):\n"
        "        j = len(sa)\n        while j > 0 and s[sa[j - 1]:] > s[i:]:\n"
        "            j -= 1\n        sa.insert(j, i)\n    return sa\n"
    ),
}


def reference(s):
    # independent of the oracle and of the library (Rule 27): selection sort
    # picking the smallest remaining suffix by an explicit character walk
    def less(i, j):
        n = len(s)
        a, b = i, j
        while a < n and b < n and s[a] == s[b]:
            a += 1
            b += 1
        if b == n:
            return False  # suffix j is a prefix of suffix i, so j sorts first
        if a == n:
            return True  # suffix i is a prefix of suffix j, so i sorts first
        return s[a] < s[b]

    remaining = list(range(len(s)))
    order = []
    while remaining:
        best = remaining[0]
        for i in remaining[1:]:
            if less(i, best):
                best = i
        remaining.remove(best)
        order.append(best)
    return order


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
        ("banana", [5, 3, 1, 0, 4, 2]),
        ("aa", [1, 0]),
        ("", []),
        ("a", [0]),
        ("aba", [2, 0, 1]),
        ("aaaa", [3, 2, 1, 0]),
        ("abab", [2, 0, 3, 1]),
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
def test_decoy_fails_on_aa():
    # the cyclic rank pair keeps the all-tied "aa" in index order
    assert lib("suffix_array_cyclic_decoy")("aa") == [0, 1]
    assert reference("aa") == [1, 0]  # "a" is a prefix of "aa", so suffix 1 first


# -- adversarial: long and periodic strings agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        assert lib("suffix_array_doubling")(s) == reference(s), s


def test_periodic_strings_refine_to_the_distinct_suffixes():
    for unit in ("ab", "aab", "ba", "cab"):
        for reps in range(1, 6):
            s = unit * reps
            assert lib("suffix_array_doubling")(s) == reference(s), s


def test_sort_slice_form_is_not_rewritten():
    # the slice form's cost hides in C builtins: its measured line growth stays
    # ~n, so the rewrite gate (the replacement must be measurably faster) holds
    # it back instead of shipping a slower-at-these-sizes sort
    report = acl.analyze_program("t.py", SURFACE["sort_slice"], opts())
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["growth"]["label"] == "~n"
    assert dyn.get("rewrite_skipped") == "replacement is not measurably faster"


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_insertion_form(tmp_path):
    # the insertion walk is visible to the line counter (~n^2), so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["insertion_slice"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library suffix_array_doubling"
    namespace = namespace_of(out.read_text())
    for s in ["banana", "aa", "", "abab", "abaaba"]:
        assert namespace["order"](s) == reference(s), s


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("suffix_array_insertion"), lib("suffix_array_doubling")
    for s in ("a" * 1200, "ab" * 600):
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
    fast = measure_growth(lib("suffix_array_doubling"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
