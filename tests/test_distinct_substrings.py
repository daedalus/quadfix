"""Tests for the distinct_substrings problem: how many distinct non-empty
substrings a text has."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "distinct_substrings"
SOURCE = (
    "def distinct_count(s):\n"
    "    seen = set()\n"
    "    for i in range(len(s)):\n"
    "        for j in range(i + 1, len(s) + 1):\n"
    "            seen.add(s[i:j])\n"
    "    return len(seen)\n"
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
    assert acl.oracle_distinct_substrings("aba") == 5  # a, b, ab, ba, aba
    assert acl.oracle_distinct_substrings("aaa") == 3  # a, aa, aaa
    assert acl.oracle_distinct_substrings("abc") == 6  # 3 + 2 + 1
    assert acl.oracle_distinct_substrings("abab") == 7  # 2 per length, 1 whole
    assert acl.oracle_distinct_substrings("aa") == 2
    assert acl.oracle_distinct_substrings("a") == 1
    assert acl.oracle_distinct_substrings("") == 0


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "s",
    [
        "",
        "a",
        "aa",
        "ab",
        "aba",
        "aaa",
        "abc",
        "ababab",
        "héllo",
        "aabcaabxaa",
    ],
)
def test_edge_cases_match_oracle(s):
    expected = acl.oracle_distinct_substrings(s)
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


def test_non_str_input_matches_oracle():
    seq = (1, 2, 1)
    expected = acl.oracle_distinct_substrings(seq)
    assert expected == 5  # control: (1,), (2,), (1,2), (2,1), (1,2,1)
    for name in impls(False):
        assert lib(name)(seq) == expected, name


def test_unhashable_elements_raise_like_oracle():
    # substrings of a list-of-lists are unhashable: oracle and impls all raise
    seq = [[1], [2]]
    for fn in [acl.oracle_distinct_substrings] + [lib(n) for n in impls(False)]:
        with pytest.raises(TypeError):
            fn(seq)


# -- falsification: the decoys are kept for minimal counterexamples ----------
def test_decoys_fail_on_their_counterexamples():
    # counting suffixes without subtracting shared prefixes: "aa" has 2, not 3
    assert lib("distinct_suffixes_decoy")("aa") != acl.oracle_distinct_substrings("aa")
    # SAM lengths summed without the suffix-link subtraction: "aa" gives 3, not 2
    assert lib("distinct_sam_nolink_decoy")("aa") != acl.oracle_distinct_substrings("aa")


# -- adversarial: uniform text, where the substring set is quadratic ----------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    cases = [
        "a" * n,
        "ab" * n,
        "a" * (n // 2) + "b" + "a" * (n // 2),
        "abcabcab" * (n // 8 or 1),
        "#" * n,
    ]
    for s in cases:
        expected = acl.oracle_distinct_substrings(s)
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
    assert namespace["distinct_count"]("aba") == 5


def test_replacement_is_faster_on_a_long_input():
    args = ("ab" * 250,)
    slow, fast = lib("distinct_substrs"), lib("distinct_sam")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("distinct_sam"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
