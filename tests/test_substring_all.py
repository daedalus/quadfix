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


# -- rabin_karp impls: rolling hash with verify, collision decoy ---------------
def test_rolling_hash_matches_oracle_on_random_pairs():
    import random

    rng = random.Random(19)
    for _ in range(400):
        text = "".join(rng.choice("ab") for _ in range(rng.randint(0, 60)))
        pat = "".join(rng.choice("ab") for _ in range(rng.randint(0, 5)))
        expected = acl.oracle_substring_all(text, pat)
        assert lib("substr_rolling")(text, pat) == expected, (text, pat)


def test_rolling_hash_handles_collisions_by_verifying():
    # base 1 mod 2 makes every equal-length window hash alike: only the slice
    # verify keeps substr_rolling exact
    assert lib("substr_rolling")("aa", "ab") == []
    assert lib("substr_rolling")("aa", "bb") == []
    assert acl.oracle_substring_all("aa", "ab") == []


def test_hash_collision_decoy_fails_on_its_counterexample():
    # hash equality treated as a match without the slice verify: ('aa', 'bb')
    # collides under base 1 mod 2, reporting [0] instead of []
    assert lib("substr_hash_decoy")("aa", "bb") == [0]
    assert acl.oracle_substring_all("aa", "bb") == []


def test_rolling_hash_non_str_input_keeps_the_scan():
    # the same fallback as substr_zfunc: non-str inputs take the slice scan
    got = lib("substr_rolling")(b"abab", b"ab")
    assert got == [0, 2]


def test_run_identifies_a_rabin_karp_user_form():
    source = (
        "def rabin_karp(text, pat):\n"
        "    n, m = len(text), len(pat)\n"
        "    if m == 0:\n"
        "        return list(range(n + 1))\n"
        "    if m > n:\n"
        "        return []\n"
        "    base, modulus = 256, 1000003\n"
        "    ph = wh = 0\n"
        "    for k in range(m):\n"
        "        ph = (ph * base + ord(pat[k])) % modulus\n"
        "        wh = (wh * base + ord(text[k])) % modulus\n"
        "    out = []\n"
        "    shift = pow(base, m - 1, modulus)\n"
        "    for i in range(n - m + 1):\n"
        "        if wh == ph and text[i : i + m] == pat:\n"
        "            out.append(i)\n"
        "        if i + m < n:\n"
        "            wh = ((wh - ord(text[i]) * shift) * base + ord(text[i + m])) % modulus\n"
        "    return out\n"
    )
    report = acl.analyze_program("t.py", source, opts())
    fn = next(f for f in report["functions"] if f["name"] == "rabin_karp")
    assert fn["dynamic"]["identified_as"] == SPEC
