"""Tests for the anagram_starts problem: start indices of the windows of s that are anagrams of p."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "anagram_starts"
NAN = acl.NAN
SOURCE = (
    "def find_anagrams(s, p):\n"
    "    key = sorted(p)\n"
    "    hits = []\n"
    "    for i in range(len(s) - len(p) + 1):\n"
    "        if sorted(s[i:i + len(p)]) == key:\n"
    "            hits.append(i)\n"
    "    return hits\n"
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


def fresh(args):
    return [list(a) if isinstance(a, list) else a for a in args]


def oracle(*args):
    return acl.oracle_anagram_starts(*fresh(args))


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
def test_oracle_values_by_hand():
    assert oracle("cbaebabacd", "abc") == [0, 6]
    assert oracle("abab", "ab") == [0, 1, 2]
    assert oracle("a", "ab") == []
    assert oracle("ab", "") == [0, 1, 2]  # the empty window matches everywhere
    assert oracle("", "") == [0]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ("", ""),
        ("", "a"),
        ("a", ""),
        ("a", "a"),
        ("ab", "ba"),
        ("aab", "abb"),
        ("aaa", "aa"),
        ("\u00e9\u00e9a", "a\u00e9"),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), fresh(args))
        assert got == ("ok", expected), (name, args)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ("cbaebabacd", "abc")
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("anagram_starts_set_decoy", ("aab", "abb")),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ("a" * n, "a" * (n // 2)),
        ("ab" * n, "ba"),
        ("abc" * n, "bca" * (n // 3)),
        (("ab" * n)[:n], "b" * n),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), (name, n, args)


def test_non_str_arguments_keep_the_sorting():
    # past the 16-character cutoff, as lists
    for args in [(list("ab" * 20), list("ba" * 8)), ([1, 2] * 20, [2, 1] * 8)]:
        fast = acl.run_safe(lib("anagram_starts_sliding"), fresh(args))
        assert fast == acl.run_safe(lib("anagram_starts_sorted"), fresh(args))


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library anagram_starts_sliding"
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [
        ("cbaebabacd", "abc"),
        ("", ""),
        ("abab", "ab"),
    ]:
        assert ns["find_anagrams"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ("ab" * 3000, "ba" * 1500)
    slow, fast = lib("anagram_starts_sorted"), lib("anagram_starts_sliding")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
