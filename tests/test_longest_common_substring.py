"""Tests for longest_common_substring: the longest string occurring in both."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "longest_common_substring"
SURFACE = {
    # the classic longest-common-suffix table
    "dp_table": (
        "def common(a, b):\n    best = ''\n"
        "    table = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]\n"
        "    for i in range(len(a)):\n        for j in range(len(b)):\n"
        "            if a[i] == b[j]:\n                table[i + 1][j + 1] = table[i][j] + 1\n"
        "                run = a[i + 1 - table[i + 1][j + 1]:i + 1]\n"
        "                if len(run) > len(best) or (len(run) == len(best) and run < best):\n"
        "                    best = run\n    return best\n"
    ),
    # every diagonal walked to its end
    "diagonal_walk": (
        "def common(a, b):\n    best = ''\n    for i in range(len(a)):\n"
        "        for j in range(len(b)):\n            t = 0\n"
        "            while i + t < len(a) and j + t < len(b) and a[i + t] == b[j + t]:\n"
        "                t += 1\n"
        "            if t > len(best) or (t == len(best) and t > 0 and a[i:i + t] < best):\n"
        "                best = a[i:i + t]\n    return best\n"
    ),
}


def reference(a, b):
    # independent of the oracle and of the library (Rule 27): every substring
    # of a rebuilt and matched position by position against b
    best = ""
    for i in range(len(a)):
        for j in range(len(b)):
            if a[i] != b[j]:
                continue
            t = 1
            while i + t < len(a) and j + t < len(b) and a[i + t] == b[j + t]:
                t += 1
            run = "".join(a[i + d] for d in range(t))
            if t > len(best) or (t == len(best) and run < best):
                best = run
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
    "a, b, expected",
    [
        ("abab", "baba", "aba"),
        ("ab", "ba", "a"),
        ("", "abc", ""),
        ("abc", "acb", "a"),
        ("banana", "ananas", "anana"),
        ("aaa", "aaaa", "aaa"),
    ],
)
def test_oracle_values_by_hand(a, b, expected):
    assert acl.SPECS[SPEC].oracle(a, b) == expected


# -- edge cases (Rule 29): empty, one character, all equal, no overlap --------
@pytest.mark.parametrize(
    "a, b",
    [
        ("", ""),
        ("a", "a"),
        ("aaaa", "aaaa"),
        ("abab", "baba"),
        ("abc", "xyz"),
        ("\u00e9a", "a\u00e9"),
    ],
)
def test_edge_cases_match_the_reference(a, b):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, b)) == ("ok", reference(a, b)), (name, a, b)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_fails_on_aba_bab():
    # the diagonal run must continue through the suffix link, not restart
    assert lib("lcs_substr_nofallback_decoy")("aba", "bab") == "ba"
    assert reference("aba", "bab") == "ab"


def test_subsequence_decoy_fails_on_abc_acb():
    # a subsequence skips positions; a substring cannot
    assert len(lib("lcs_substring_subseq_decoy")("abc", "acb")) == 2
    assert reference("abc", "acb") == "a"


# -- adversarial: long and periodic strings agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        a = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        b = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        assert lib("lcs_substr_automaton")(a, b) == reference(a, b), (a, b)


def test_periodic_pairs_match_the_reference():
    for unit in ("ab", "aab", "ba"):
        for reps in range(1, 5):
            a, b = unit * reps, unit[::-1] * reps
            assert lib("lcs_substr_automaton")(a, b) == reference(a, b), (a, b)


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_dp_table(tmp_path):
    # the table fill is O(len(a) * len(b)) visible lines, so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["dp_table"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library lcs_substr_automaton"
    namespace = namespace_of(out.read_text())
    for a, b in [("abab", "baba"), ("banana", "ananas"), ("", "x"), ("ab", "ba")]:
        assert namespace["common"](a, b) == reference(a, b), (a, b)


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("lcs_substr_dp"), lib("lcs_substr_automaton")
    for a, b in (("a" * 800, "a" * 800), ("ab" * 400, "ba" * 400)):
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(a, b)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(a, b)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(lib("lcs_substr_automaton"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
