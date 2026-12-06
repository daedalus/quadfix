"""Tests for the substring_all problem: every start of a pattern in a text, overlapping matches included."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "substring_all"
NAN = acl.NAN
SOURCE = (
    "def find_all(text, pat):\n"
    "    result = []\n"
    "    for i in range(len(text) - len(pat) + 1):\n"
    "        if text[i : i + len(pat)] == pat:\n"
    "            result.append(i)\n"
    "    return result\n"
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
    assert acl.oracle_substring_all("aaaa", "aa") == [0, 1, 2]  # overlapping
    assert acl.oracle_substring_all("abcabc", "bc") == [1, 4]
    assert acl.oracle_substring_all("abc", "x") == []
    assert acl.oracle_substring_all("ab", "") == [0, 1, 2]
    assert acl.oracle_substring_all("", "") == [0]
    assert acl.oracle_substring_all("ab", "abc") == []


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    ("text", "pat"),
    [
        ("", ""),
        ("", "a"),
        ("a", ""),
        ("a", "a"),
        ("aaaaa", "aa"),
        ("aaaaa", "aaaaa"),
        ("aaaaa", "aaaaaa"),
        ("abababab", "abab"),
        ("a#b#a", "#"),
        ("a#b", "a#"),
        ("héllo wörld", "ö"),
        ("ab" * 20, "ba"),
    ],
)
def test_edge_cases_match_oracle(text, pat):
    expected = acl.oracle_substring_all(text, pat)
    for name in impls(False):
        got = acl.run_safe(lib(name), (text, pat))
        assert got == ("ok", expected), (name, text, pat)


def test_non_str_input_keeps_the_scan():
    text, pat = [1, 2, 1, 2, 1], [1, 2, 1]
    expected = acl.oracle_substring_all(text, pat)
    assert expected == [0, 2]  # control
    for name in impls(False):
        assert lib(name)(text, pat) == expected, name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # resumes after the match, like str.count: the overlap at 1 is lost
    assert lib("substr_disjoint_decoy")("aaa", "aa") != acl.oracle_substring_all("aaa", "aa")
    # the empty pattern matches at every position
    assert lib("substr_empty_decoy")("ab", "") != acl.oracle_substring_all("ab", "")


# -- adversarial: periodic text, almost-matching patterns ----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        ("a" * n, "a" * (n // 2)),
        ("a" * n, "a" * (n // 2 - 1) + "b"),
        ("ab" * n, "abab"),
        ("ab" * n, "aba" * (n // 3 or 1)),
    ]
    for text, pat in cases:
        expected = acl.oracle_substring_all(text, pat)
        for name in impls(False):
            assert lib(name)(text, pat) == expected, (name, n, pat[:4])


# -- wiring: --run identifies it; the C scan beats Z at --run sizes, so no rewrite --
def test_run_identifies_but_withholds_a_slower_rewrite(tmp_path):
    # slice compares run at memcmp speed: below ~50k characters the Python Z-function
    # is slower, and quadfix must not apply a rewrite it measured as no faster (Rule 33)
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert dyn["rewrite_skipped"] == "replacement is not measurably faster"
    assert not out.exists()


def test_z_function_wins_on_a_long_near_match():
    args = ("a" * 100_000, "a" * 49_999 + "b")
    slow, fast = lib("substr_naive"), lib("substr_zfunc")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
