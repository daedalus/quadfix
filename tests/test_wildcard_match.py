"""Tests for wildcard_match: does p (with ? and *) match the whole of s."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "wildcard_match"
SURFACE = {
    # the two-row table, every prefix pair decided once
    "dp_rows": (
        "def matches(s, p):\n    prev = [False] * (len(s) + 1)\n    prev[0] = True\n"
        "    for j in range(len(p)):\n        cur = [False] * (len(s) + 1)\n"
        "        if p[j] == '*':\n            cur[0] = prev[0]\n"
        "        for i in range(len(s)):\n            if p[j] == '*':\n"
        "                cur[i + 1] = cur[i] or prev[i + 1]\n"
        "            elif p[j] == '?' or p[j] == s[i]:\n                cur[i + 1] = prev[i]\n"
        "        prev = cur\n    return prev[len(s)]\n"
    ),
    # the memoized recursion over the definition
    "rec_memo": (
        "def matches(s, p):\n    memo = {}\n"
        "    def match(i, j):\n        if (i, j) in memo:\n            return memo[(i, j)]\n"
        "        if j == len(p):\n            return i == len(s)\n"
        "        if p[j] == '*':\n            r = match(i, j + 1) or (i < len(s) and match(i + 1, j))\n"
        "        else:\n"
        "            r = i < len(s) and (p[j] == '?' or p[j] == s[i]) and match(i + 1, j + 1)\n"
        "        memo[(i, j)] = r\n        return r\n    return match(0, 0)\n"
    ),
}


def reference(s, p):
    # independent of the oracle and of the library (Rule 27): the set of
    # reachable (text position, pattern position) states, advanced one
    # pattern character at a time, every star run enumerated by hand
    states = {(0, 0)}
    for j, ch in enumerate(p):
        nxt = set()
        for i, _j in states:
            if ch == "*":
                for k in range(i, len(s) + 1):
                    nxt.add((k, j + 1))
            elif i < len(s) and (ch == "?" or ch == s[i]):
                nxt.add((i + 1, j + 1))
        states = nxt
        if not states:
            return False
    return any(i == len(s) for i, _j in states)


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
    # the memoized form nests a helper: pick the outer function by name
    outer = next(f for f in report["functions"] if f["name"] == "matches")
    assert outer["dynamic"]["identified_as"] == SPEC


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "s, p, expected",
    [
        ("ab", "a?", True),
        ("", "*", True),
        ("", "?", False),
        ("abc", "*c", True),
        ("abc", "a*", True),
        ("abc", "*d", False),
        ("", "", True),
        ("aab", "*b", True),
        ("baa", "a*", False),
    ],
)
def test_oracle_values_by_hand(s, p, expected):
    assert acl.SPECS[SPEC].oracle(s, p) is expected


# -- edge cases (Rule 29): empty, star-only, many stars, question marks -------
@pytest.mark.parametrize(
    "s, p",
    [("", ""), ("", "**"), ("a", "*"), ("a", "?"), ("aaaa", "*"), ("abab", "*b*"), ("abc", "???")],
)
def test_edge_cases_match_the_reference(s, p):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s, p)) == ("ok", reference(s, p)), (name, s, p)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoy_fails_on_empty_string_star():
    # a star matches the empty run too
    assert lib("wildcard_match_emptystar_decoy")("", "*") is False
    assert reference("", "*") is True


# -- adversarial: long and backtracking-heavy pairs agree with the reference --
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        p = "".join(rng.choice("ab*?") for _ in range(rng.randint(0, 60)))
        assert lib("wildcard_match_greedy")(s, p) == reference(s, p), (s, p)


def test_star_backtracking_pairs_match_the_reference():
    # the remembered star must eat one more character on every failure
    for s in ("aab", "abab", "aabab", "ababab", "aaabbb"):
        for p in ("*b", "*ab", "*b*", "a*b", "*ab*", "?*b"):
            assert lib("wildcard_match_greedy")(s, p) == reference(s, p), (s, p)


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_dp_table(tmp_path):
    # the table fill is O(len(s) * len(p)) visible lines, so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["dp_rows"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library wildcard_match_greedy"
    namespace = namespace_of(out.read_text())
    for s, p in [("ab", "a?"), ("", "*"), ("aab", "*b"), ("abc", "*d")]:
        assert namespace["matches"](s, p) == reference(s, p), (s, p)


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("wildcard_match_dp"), lib("wildcard_match_greedy")
    pairs = (("a" * 1000, "a" * 500 + "*" + "a" * 500), ("a" * 1000, "*a" * 500))
    for s, p in pairs:
        best_slow = best_fast = float("inf")
        for _ in range(3):
            t0 = time.perf_counter()
            expected = slow(s, p)
            best_slow = min(best_slow, time.perf_counter() - t0)
            t0 = time.perf_counter()
            got = fast(s, p)
            best_fast = min(best_fast, time.perf_counter() - t0)
        assert got == expected
        assert best_fast < best_slow


def test_growth_is_linear_for_the_fast_form():
    fast = measure_growth(lib("wildcard_match_greedy"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
