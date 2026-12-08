"""Tests for the prefix_function problem: pi[i] is the length of the longest
proper border of s[:i+1] (equal proper prefix and suffix)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "prefix_function"
SOURCE = (
    "def prefix_values(s):\n"
    "    result = []\n"
    "    for i in range(len(s)):\n"
    "        best = 0\n"
    "        for k in range(1, i + 1):\n"
    "            if s[:k] == s[i + 1 - k : i + 1]:\n"
    "                best = k\n"
    "        result.append(best)\n"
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
    assert acl.oracle_prefix_function("ababaca") == [0, 0, 1, 2, 3, 0, 1]
    assert acl.oracle_prefix_function("aaab") == [0, 1, 2, 0]
    assert acl.oracle_prefix_function("aaaa") == [0, 1, 2, 3]
    assert acl.oracle_prefix_function("abcab") == [0, 0, 0, 1, 2]
    assert acl.oracle_prefix_function("a") == [0]
    assert acl.oracle_prefix_function("") == []


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "s",
    [
        "",
        "a",
        "aa",
        "ab",
        "aaaa",
        "ababab",
        "aaabaaa",
        "abcababcab",
        "héllo",
        "ababaca",
    ],
)
def test_edge_cases_match_oracle(s):
    expected = acl.oracle_prefix_function(s)
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


def test_non_str_input_matches_oracle():
    seq = [1, 2, 1, 2, 1, 3]
    expected = acl.oracle_prefix_function(seq)
    assert expected == [0, 0, 1, 2, 3, 0]  # control
    for name in impls(False):
        assert lib(name)(seq) == expected, name


# -- falsification: the decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # one fallback step where the link chain must be followed to 0
    assert lib("pi_onejump_decoy")("aaab") != acl.oracle_prefix_function("aaab")


# -- adversarial: uniform text, where every border candidate is near-equal ----
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        "a" * n,
        "ab" * n,
        "a" * n + "b",
        "aaab" * (n // 4 or 1),
        "#" * n,
    ]
    for s in cases:
        expected = acl.oracle_prefix_function(s)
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
    assert namespace["prefix_values"]("ababaca") == [0, 0, 1, 2, 3, 0, 1]


def test_replacement_is_faster_on_a_long_input():
    args = ("a" * 3000 + "b",)
    slow, fast = lib("pi_naive"), lib("pi_kmp")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("pi_kmp"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
