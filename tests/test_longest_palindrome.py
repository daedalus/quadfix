"""Tests for the longest_palindrome problem: length of the longest palindromic substring."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "longest_palindrome"
NAN = acl.NAN
SOURCE = (
    "def longest_pal(s):\n"
    "    best = 0\n"
    "    for c in range(len(s)):\n"
    "        for lo, hi in ((c, c), (c, c + 1)):\n"
    "            while lo >= 0 and hi < len(s) and s[lo] == s[hi]:\n"
    "                lo -= 1\n"
    "                hi += 1\n"
    "            if hi - lo - 1 > best:\n"
    "                best = hi - lo - 1\n"
    "    return best\n"
)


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


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_longest_palindrome("babad") == 3  # bab or aba
    assert acl.oracle_longest_palindrome("cbbd") == 2  # even
    assert acl.oracle_longest_palindrome("abba") == 4
    assert acl.oracle_longest_palindrome("abc") == 1
    assert acl.oracle_longest_palindrome("") == 0
    assert acl.oracle_longest_palindrome("a") == 1


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "s",
    [
        "",
        "a",
        "aa",
        "ab",
        "aaaa",
        "abcba",
        "abccba",
        "#",
        "a#a",
        "###",
        "#a#",
        "ab#ba",
        "héllo olléh",
        "abcd",
    ],
)
def test_edge_cases_match_oracle(s):
    expected = acl.oracle_longest_palindrome(s)
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # odd centres only: "aa" is an even palindrome
    assert lib("pal_odd_decoy")("aa") != acl.oracle_longest_palindrome("aa")
    # even centres only: "a" is an odd palindrome
    assert lib("pal_even_decoy")("a") != acl.oracle_longest_palindrome("a")


# -- adversarial: separators in the text, uniform and nested palindromes -------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        "a" * n,
        "ab" * n,
        "a" * n + "b" + "a" * n,
        "#" * n,
        "#a" * n,
        "ab" * (n // 2) + "ba" * (n // 2),
    ]
    for s in cases:
        expected = acl.oracle_longest_palindrome(s)
        for name in impls(False):
            assert lib(name)(s) == expected, (name, n, s[:4])


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert namespace["longest_pal"]("babad") == 3


def test_replacement_is_faster_on_a_long_input():
    args = ("a" * 3000,)
    slow, fast = lib("pal_expand"), lib("pal_manacher")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
