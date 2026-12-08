"""Tests for the lcs_length problem: length of the longest common subsequence
of two texts (not substring: matches need not be contiguous)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "lcs_length"
SOURCE = (
    "def lcs_len(a, b):\n"
    "    prev = [0] * (len(a) + 1)\n"
    "    for j in range(1, len(b) + 1):\n"
    "        cur = [0] * (len(a) + 1)\n"
    "        for i in range(1, len(a) + 1):\n"
    "            if a[i - 1] == b[j - 1]:\n"
    "                cur[i] = prev[i - 1] + 1\n"
    "            else:\n"
    "                cur[i] = max(prev[i], cur[i - 1])\n"
    "        prev = cur\n"
    "    return prev[len(a)]\n"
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
    assert acl.oracle_lcs_length("abcde", "ace") == 3  # "ace"
    assert acl.oracle_lcs_length("abc", "ac") == 2  # "ac", not contiguous in the first
    assert acl.oracle_lcs_length("abc", "def") == 0
    assert acl.oracle_lcs_length("aaa", "aa") == 2
    assert acl.oracle_lcs_length("abcba", "abcba") == 5
    assert acl.oracle_lcs_length("", "abc") == 0
    assert acl.oracle_lcs_length("", "") == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a,b",
    [
        ("", ""),
        ("a", ""),
        ("", "a"),
        ("a", "a"),
        ("a", "b"),
        ("aaa", "aa"),
        ("abc", "ac"),
        ("héllo", "hello"),
        ("aaaa", "aa"),
        ("abcde", "ace"),
    ],
)
def test_edge_cases_match_oracle(a, b):
    expected = acl.oracle_lcs_length(a, b)
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, b)) == ("ok", expected), (name, a, b)


def test_non_str_input_matches_oracle():
    a, b = [1, 2, 3], [1, 3]
    expected = acl.oracle_lcs_length(a, b)
    assert expected == 2  # control
    for name in impls(False):
        assert lib(name)(a, b) == expected, name


def test_unhashable_elements_match_oracle():
    a, b = [[1], [2]], [[1]]
    expected = acl.oracle_lcs_length(a, b)
    assert expected == 1  # control
    for name in impls(False):
        assert lib(name)(a, b) == expected, name


# -- falsification: the decoys are kept for minimal counterexamples ----------
def test_decoys_fail_on_their_counterexamples():
    # longest common substring, not subsequence: "ac" is not contiguous in "abc"
    assert lib("lcs_substring_decoy")("abc", "ac") != acl.oracle_lcs_length("abc", "ac")
    # bitset shift without the |1: the single match never lands
    assert lib("lcs_bitset_noshift_decoy")("a", "a") != acl.oracle_lcs_length("a", "a")


# -- adversarial: near-identical texts, where the DP table is all matches -----
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        ("a" * n, "a" * n),
        ("ab" * n, "ba" * n),
        ("a" * (n // 2) + "b" + "a" * (n // 2), "b" + "a" * n),
        ("#a" * n, "a#" * n),
    ]
    for a, b in cases:
        expected = acl.oracle_lcs_length(a, b)
        for name in impls(False):
            assert lib(name)(a, b) == expected, (name, n, a[:4], b[:4])


# -- wiring: --run identifies it, measures it, rewrites it -------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert namespace["lcs_len"]("abcde", "ace") == 3


def test_replacement_is_faster_on_a_long_input():
    args = ("a" * 700, "a" * 700)
    slow, fast = lib("lcs_dp"), lib("lcs_bitset")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("lcs_bitset"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
