"""Tests for lcp_array: longest common prefixes of adjacent suffix-array neighbours."""

from __future__ import annotations

import argparse
import itertools
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "lcp_array"
SURFACE = {
    # every adjacent pair expanded character by character
    "pairwise_walk": (
        "def neighbours(s):\n    sa = sorted(range(len(s)), key=lambda i: s[i:])\n"
        "    lcp = []\n    for pos in range(len(sa) - 1):\n"
        "        a, b = sa[pos], sa[pos + 1]\n        h = 0\n"
        "        while a + h < len(s) and b + h < len(s) and s[a + h] == s[b + h]:\n"
        "            h += 1\n        lcp.append(h)\n    return lcp\n"
    ),
    # every adjacent pair expanded by growing slice equality
    "slice_grow": (
        "def neighbours(s):\n    sa = sorted(range(len(s)), key=lambda i: s[i:])\n"
        "    lcp = []\n    for pos in range(len(sa) - 1):\n"
        "        a, b = sa[pos], sa[pos + 1]\n        h = 0\n"
        "        while a + h < len(s) and b + h < len(s) and s[a:a + h + 1] == s[b:b + h + 1]:\n"
        "            h += 1\n        lcp.append(h)\n    return lcp\n"
    ),
}


def reference(s):
    # independent of the oracle and of the library (Rule 27): tuple-sorted
    # suffixes, the prefix length grown by slice equality
    pairs = sorted((s[i:], i) for i in range(len(s)))
    out = []
    for (_sa, a), (_sb, b) in zip(pairs, pairs[1:], strict=False):
        t = 0
        while a + t + 1 <= len(s) and b + t + 1 <= len(s) and s[a : a + t + 1] == s[b : b + t + 1]:
            t += 1
        out.append(t)
    return out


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
        ("banana", [1, 3, 0, 0, 2]),
        ("aa", [1]),
        ("", []),
        ("a", []),
        ("aaa", [1, 2]),
        ("abab", [2, 0, 1]),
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
    # the LCP stored per text position instead of per sorted position
    assert lib("lcp_array_slot_decoy")("aaa") == [2, 1]
    assert reference("aaa") == [1, 2]  # "a" vs "aa" gives 1, "aa" vs "aaa" gives 2


# -- adversarial: long and periodic strings agree with the reference ----------
@pytest.mark.parametrize("seed", range(5))
def test_random_long_strings_match_the_reference(seed):
    rng = random.Random(seed)
    for _ in range(40):
        s = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        assert lib("lcp_array_kasai")(s) == reference(s), s


def test_periodic_strings_match_the_reference():
    for unit in ("ab", "aab", "ba", "cab"):
        for reps in range(1, 6):
            s = unit * reps
            assert lib("lcp_array_kasai")(s) == reference(s), s


# -- wiring --------------------------------------------------------------------
def test_run_rewrites_the_pairwise_walk(tmp_path):
    # the pairwise walk is O(n^2) on all-equal strings and the line counter
    # sees every step, so it is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["pairwise_walk"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library lcp_array_kasai"
    namespace = namespace_of(out.read_text())
    for s in ["banana", "aa", "", "abab", "abaaba"]:
        assert namespace["neighbours"](s) == reference(s), s


# -- growth: the fast form is never slower on a large input ---------------------
def test_fast_is_faster_than_the_slow_form_on_a_large_input():
    slow, fast = lib("lcp_array_pairwise"), lib("lcp_array_kasai")
    for s in ("a" * 600, "ab" * 300):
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
    fast = measure_growth(lib("lcp_array_kasai"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert fast.label == "~n"
