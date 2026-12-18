"""Tests for longest_valid_parentheses: an index stack instead of every start."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "longest_valid_parentheses"
SURFACE = (
    "def longest(s):\n"
    "    best = 0\n"
    "    for i in range(len(s)):\n"
    "        depth = 0\n"
    "        for j in range(i, len(s)):\n"
    "            if s[j] == '(':\n"
    "                depth += 1\n"
    "            elif s[j] == ')':\n"
    "                depth -= 1\n"
    "            else:\n"
    "                break\n"
    "            if depth < 0:\n"
    "                break\n"
    "            if depth == 0:\n"
    "                best = max(best, j - i + 1)\n"
    "    return best\n"
)


def reference(s):
    """Repeatedly delete '()' pairs from every substring (Rule 27)."""
    best = 0
    for i in range(len(s)):
        for j in range(i + 2, len(s) + 1, 2):
            t = s[i:j]
            while "()" in t:
                t = t.replace("()", "")
            if t == "":
                best = max(best, j - i)
    return best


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
    ("", 0),
    ("(", 0),
    (")(", 0),
    ("()", 2),
    ("(()", 2),
    (")()())", 4),
    ("()(())", 6),
    ("()x()", 2),  # another character breaks the run
    ("((((", 0),
]


@pytest.mark.parametrize("s, want", HAND)
def test_values_by_hand(s, want):
    assert acl.SPECS[SPEC].oracle(s) == want
    assert reference(s) == want
    assert lib("lvp_stack")(s) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # one left-to-right counter pass never closes an open run on the right
    assert lib("lvp_onepass_decoy")("(()") == 0
    assert reference("(()") == 2


# -- adversarial: a list of characters, unicode, long random input ----------
@pytest.mark.parametrize(
    "s",
    [
        list("(()())"),
        "(\u0028)\u0029()",
        "".join(random.Random(4).choice("(()") for _ in range(200)),
        "(" * 150 + ")" * 149,
    ],
)
def test_adversarial_inputs(s):
    assert lib("lvp_stack")(s) == reference("".join(s))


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
    assert dyn["replacement"]["origin"] == "library lvp_stack"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["longest"](")()())") == 4
