"""Tests for longest_common_prefix: the min/max trick instead of rescanning slices."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "longest_common_prefix"
SURFACE = (
    "def shared_prefix(words):\n"
    "    if not words:\n"
    "        return ''\n"
    "    first = words[0]\n"
    "    k = len(first)\n"
    "    while k > 0 and not all(w[:k] == first[:k] for w in words):\n"
    "        k -= 1\n"
    "    return first[:k]\n"
)


def reference(words):
    """Pairwise character compare, independent of the oracle (Rule 27)."""
    if not words:
        return ""
    prefix = words[0]
    for w in words[1:]:
        k = 0
        while k < len(prefix) and k < len(w) and prefix[k] == w[k]:
            k += 1
        prefix = prefix[:k]
    return prefix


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
    ([], ""),
    (["abc"], "abc"),
    (["abc", "abd"], "ab"),
    (["ab", "abc"], "ab"),  # the shorter word is a prefix
    (["", "abc"], ""),
    (["ab", "ac", "ad"], "a"),
    (["same", "same"], "same"),
]


@pytest.mark.parametrize("words, want", HAND)
def test_values_by_hand(words, want):
    assert acl.SPECS[SPEC].oracle(words) == want
    assert reference(words) == want
    assert lib("lcp_minmax")(words) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the shortest word alone is not the common prefix
    assert lib("lcp_shortest_decoy")(["ab", "ac", "abc"]) == "ab"
    assert reference(["ab", "ac", "abc"]) == "a"
    # the prefix of the minimum alone is too long ([ab, ac] share only a)
    assert lib("lcp_min_only_decoy")(["ab", "ac"]) == "ab"
    assert reference(["ab", "ac"]) == "a"


# -- adversarial: empty words, shared long runs, a long list ------------------
@pytest.mark.parametrize(
    "words",
    [
        [""],
        ["", ""],
        ["a" * 100, "a" * 99],
        ["x" * 50 + "y", "x" * 50 + "z"],
        ["prefix" + str(i) for i in range(50)],
    ],
)
def test_adversarial_inputs(words):
    assert lib("lcp_minmax")(words) == reference(words)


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
    assert dyn["replacement"]["origin"] == "library lcp_minmax"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["shared_prefix"](["abc", "abd"]) == "ab"
