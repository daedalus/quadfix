"""Tests for the group_anagrams problem: words with the same letter counts grouped, in order."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "group_anagrams"
NAN = acl.NAN
SOURCE = (
    "def bucket_words(ws):\n"
    "    out = []\n"
    "    for w in ws:\n"
    "        placed = False\n"
    "        for grp in out:\n"
    "            if sorted(grp[0]) == sorted(w):\n"
    "                grp.append(w)\n"
    "                placed = True\n"
    "                break\n"
    "        if not placed:\n"
    "            out.append([w])\n"
    "    return out\n"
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
    return acl.oracle_group_anagrams(*fresh(args))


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
    words = ["eat", "tea", "tan", "ate", "nat", "bat"]
    assert oracle(words) == [["eat", "tea", "ate"], ["tan", "nat"], ["bat"]]
    assert oracle([]) == []
    assert oracle([""]) == [[""]]
    assert oracle(["a", "a"]) == [["a", "a"]]
    assert oracle(["ab", "aab"]) == [["ab"], ["aab"]]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ([],),
        ([""],),
        (["", ""],),
        (["a", ""],),
        (["ab", "ba", "ab"],),
        (["a", "aa"],),
        (["\u00e9", "e"],),
        (["abc", "cab", "bca", "abd"],),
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
        args = (["eat", "tea", "tan"],)
        before = fresh(args)
        lib(name)(*fresh(args))
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("group_anagrams_set_decoy", (["a", "aa"],)),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), fresh(args)) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ([chr(0x4E00 + i) for i in range(n)],),
        (["ab", "ba"] * n,),
        (["a" * i for i in range(n)],),
        ([str(i) for i in range(n)],),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), fresh(args)) == ("ok", expected), (name, n, args)


def test_non_str_words_keep_the_scan():
    # past the 16-word cutoff
    for args in [([[1, 2], [2, 1], [3]] * 6,), ([(1,), "a"] * 9,)]:
        fast = acl.run_safe(lib("group_anagrams_dict"), fresh(args))
        assert fast == acl.run_safe(lib("group_anagrams_scan"), fresh(args))


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library group_anagrams_dict"
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [
        (["eat", "tea", "tan"],),
        ([],),
        (["a", "aa"],),
    ]:
        assert ns["bucket_words"](*fresh(args)) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ([chr(0x4E00 + i) for i in range(1500)],)
    slow, fast = lib("group_anagrams_scan"), lib("group_anagrams_dict")
    t0 = time.perf_counter()
    expected = slow(*fresh(args))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*fresh(args))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
