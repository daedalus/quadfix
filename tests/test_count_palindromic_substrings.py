"""Tests for count_palindromic_substrings: Manacher radii summed in one pass."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "count_palindromic_substrings"
SURFACE = (
    "def count_pal(s):\n"
    "    total = 0\n"
    "    for i in range(len(s)):\n"
    "        for j in range(i, len(s)):\n"
    "            t = s[i : j + 1]\n"
    "            if t == t[::-1]:\n"
    "                total += 1\n"
    "    return total\n"
)


def reference(s):
    """Centre expansion by hand, independent of the oracle (Rule 27)."""
    total = 0
    n = len(s)
    for c in range(n):
        for lo, hi in ((c, c), (c - 1, c)):
            while lo >= 0 and hi < n and s[lo] == s[hi]:
                total += 1
                lo -= 1
                hi += 1
    return total


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    ("", 0),
    ("a", 1),
    ("aa", 3),  # a, a, aa
    ("ab", 2),
    ("aaa", 6),  # 3 odd + 2 even of length 2 + 1 of length 3
    ("aba", 4),  # a, b, a, aba
    ("abba", 6),  # a, b, b, a, bb, abba
]


@pytest.mark.parametrize("s, want", HAND)
def test_values_by_hand(s, want):
    assert acl.SPECS[SPEC].oracle(s) == want
    assert reference(s) == want
    assert lib("pal_count_manacher")(s) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # distinct palindromes only: "aaa" has 3, not 6 occurrences
    assert lib("pal_distinct_decoy")("aaa") == 3
    assert reference("aaa") == 6
    # even-length centres forgotten: "aa" counts 2, not 3
    assert lib("palcount_odd_decoy")("aa") == 2
    assert reference("aa") == 3


# -- adversarial: one long run, alternating, a long input ---------------------
@pytest.mark.parametrize(
    "s",
    [
        "a" * 100,
        "ab" * 50,
        "abcba" * 20,
        "aabbaabbaabb",
    ],
)
def test_adversarial_inputs(s):
    assert lib("pal_count_manacher")(s) == reference(s)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library pal_count_manacher"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["count_pal"]("abba") == 6
