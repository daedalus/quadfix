"""Tests for decode_string: nested k[...] decoded by one stack pass."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "decode_string"
SURFACE = (
    "def decode(s):\n"
    "    open_at = s.find('[')\n"
    "    if open_at < 0:\n"
    "        return s\n"
    "    start = open_at\n"
    "    while start > 0 and s[start - 1].isdigit():\n"
    "        start -= 1\n"
    "    num = int(s[start:open_at]) if start < open_at else 1\n"
    "    depth = 1\n"
    "    j = open_at + 1\n"
    "    while depth:\n"
    "        if s[j] == '[':\n"
    "            depth += 1\n"
    "        elif s[j] == ']':\n"
    "            depth -= 1\n"
    "        j += 1\n"
    "    inner = decode(s[open_at + 1 : j - 1])\n"
    "    return decode(s[:start]) + num * inner + decode(s[j:])\n"
)


def reference(s):
    """Rebuild by repeatedly expanding the innermost bracket (Rule 27)."""
    import re

    while "[" in s:
        m = re.search(r"(\d+)\[([^\[\]]*)\]", s)
        if not m:
            break
        s = s[: m.start()] + int(m.group(1)) * m.group(2) + s[m.end() :]
    return s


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
    ("", ""),
    ("abc", "abc"),
    ("3[a]", "aaa"),
    ("3[a]2[bc]", "aaabcbc"),
    ("2[a3[b]]", "abbbabbb"),
    ("12[a]", "a" * 12),  # two digits are one number
    ("2[3[a]b]", "aaabaaab"),
]


@pytest.mark.parametrize("s, want", HAND)
def test_values_by_hand(s, want):
    assert acl.SPECS[SPEC].oracle(s) == want
    assert reference(s) == want
    assert lib("decode_stack")(s) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # one digit at a time: 12[a] becomes 1*2 a's
    assert lib("decode_onedigit_decoy")("12[a]") == "aa"
    assert reference("12[a]") == "a" * 12
    # the repeated group lands before the prefix: "a2[b]" puts "a" last
    assert lib("decode_swap_decoy")("a2[b]") == "bba"
    assert reference("a2[b]") == "abb"


# -- adversarial: deep nesting, many groups, a long input ---------------------
@pytest.mark.parametrize(
    "s",
    [
        "1[" * 30 + "a" + "]" * 30,
        "2[a]" * 50,
        "10[ab]" * 10,
        "3[" + "2[a]" * 10 + "]",
    ],
)
def test_adversarial_inputs(s):
    assert lib("decode_stack")(s) == reference(s)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[10, 20, 40],
        time_sizes=[25, 50, 100],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library decode_stack"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["decode"]("3[a]2[bc]") == "aaabcbc"
