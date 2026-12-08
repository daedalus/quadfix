"""Tests for the palindrome_radii problem: for each centre, how many odd
palindromes are centred there (d1) and how many even palindromes end there
(d2, centre between i-1 and i)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "palindrome_radii"
SOURCE = (
    "def radii(s):\n"
    "    n = len(s)\n"
    "    odd = [0] * n\n"
    "    even = [0] * n\n"
    "    for c in range(n):\n"
    "        lo = hi = c\n"
    "        while lo >= 0 and hi < n and s[lo] == s[hi]:\n"
    "            odd[c] += 1\n"
    "            lo -= 1\n"
    "            hi += 1\n"
    "        lo, hi = c - 1, c\n"
    "        while lo >= 0 and hi < n and s[lo] == s[hi]:\n"
    "            even[c] += 1\n"
    "            lo -= 1\n"
    "            hi += 1\n"
    "    return (odd, even)\n"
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
    assert acl.oracle_palindrome_radii("abba") == ([1, 1, 1, 1], [0, 0, 2, 0])
    assert acl.oracle_palindrome_radii("aaa") == ([1, 2, 1], [0, 1, 1])
    assert acl.oracle_palindrome_radii("aa") == ([1, 1], [0, 1])
    assert acl.oracle_palindrome_radii("abc") == ([1, 1, 1], [0, 0, 0])
    assert acl.oracle_palindrome_radii("a") == ([1], [0])
    assert acl.oracle_palindrome_radii("") == ([], [])


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "s",
    [
        "",
        "a",
        "aa",
        "ab",
        "aba",
        "abba",
        "aaa",
        "aaaa",
        "abcba",
        "héllo",
        "abacaba",
    ],
)
def test_edge_cases_match_oracle(s):
    expected = acl.oracle_palindrome_radii(s)
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


def test_non_str_input_matches_oracle():
    seq = [1, 2, 1]
    expected = acl.oracle_palindrome_radii(seq)
    assert expected == ([1, 2, 1], [0, 0, 0])  # control
    for name in impls(False):
        assert lib(name)(seq) == expected, name


# -- falsification: the decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # even palindromes dropped: "aa" should give even[1] = 1, the decoy gives 0
    assert lib("radii_odd_only_decoy")("aa") != acl.oracle_palindrome_radii("aa")


# -- adversarial: uniform text, where expansion re-walks every centre ---------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        "a" * n,
        "ab" * n,
        "a" * (n // 2) + "b" + "a" * (n // 2),
        "abba" * (n // 4 or 1),
        "#" * n,
    ]
    for s in cases:
        expected = acl.oracle_palindrome_radii(s)
        for name in impls(False):
            assert lib(name)(s) == expected, (name, n, s[:4])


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
    assert namespace["radii"]("abba") == ([1, 1, 1, 1], [0, 0, 2, 0])


def test_replacement_is_faster_on_a_long_input():
    args = ("a" * 2000,)
    slow, fast = lib("radii_expand"), lib("radii_manacher")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("radii_manacher"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
