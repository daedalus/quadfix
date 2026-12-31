"""Tests for like_match: SQL LIKE with % and _, matched case-insensitively."""

from __future__ import annotations

import argparse
import re

import pytest

import quadfix.acl as acl

SPEC = "like_match"
SOURCE = (
    "def matches(value, pattern):\n"
    "    if not isinstance(value, str):\n"
    "        return False\n"
    "    n, m = len(value), len(pattern)\n"
    "    table = [[False] * (m + 1) for _ in range(n + 1)]\n"
    "    table[0][0] = True\n"
    "    for j in range(1, m + 1):\n"
    "        if pattern[j - 1] == '%':\n"
    "            table[0][j] = table[0][j - 1]\n"
    "    for i in range(1, n + 1):\n"
    "        for j in range(1, m + 1):\n"
    "            ch = pattern[j - 1]\n"
    "            if ch == '%':\n"
    "                table[i][j] = table[i - 1][j] or table[i][j - 1]\n"
    "            elif ch == '_' or ch.lower() == value[i - 1].lower():\n"
    "                table[i][j] = table[i - 1][j - 1]\n"
    "    return table[n][m]\n"
)


def reference(value, pattern):
    """Independent reference through Python's own regex engine."""
    if not isinstance(value, str):
        return False
    regex = "".join("." if c == "_" else ".*" if c == "%" else re.escape(c) for c in pattern)
    return re.fullmatch(regex, value, re.IGNORECASE | re.DOTALL) is not None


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
        time_sizes=[500, 1000, 2000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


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
    ("", "", True),
    ("", "%", True),
    ("", "_", False),
    ("abc", "abc", True),
    ("abc", "ABC", True),  # case-insensitive
    ("abc", "a%c", True),
    ("abc", "%b%", True),
    ("abc", "%%%", True),
    ("abc", "a_c", True),
    ("abc", "a_", False),
    ("abc", "b%", False),
    ("abc", "a%", True),
    ("a\nb", "a%b", True),  # % matches a newline too
    ("abc", "a_c", True),
    (None, "%", False),  # a non-string value matches nothing
    (123, "%", False),
]


@pytest.mark.parametrize("value, pattern, want", HAND)
def test_values_by_hand(value, pattern, want):
    assert acl.SPECS[SPEC].oracle(value, pattern) is want
    assert reference(value, pattern) is want
    for name in impls(False):
        assert lib(name)(value, pattern) is want, name


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "value, pattern",
    [
        ("", ""),
        ("a", ""),
        ("", "%_%"),
        ("a", "%_%"),
        ("aa", "%a%a%"),
        ("aaaa", "%a%a%b"),
        ("abc", "a_b_c"),
        ("abc", "a__c"),
        ("abc", "A%C"),
        ("\n", "%"),
        ("line1\nline2", "line1%line2"),
        ("abc", "%" * 5),
        (None, ""),
        ([], "%"),
    ],
)
def test_edge_cases_match_oracle(value, pattern):
    expected = acl.SPECS[SPEC].oracle(value, pattern)
    assert expected is reference(value, pattern)
    for name in impls(False):
        assert acl.run_safe(lib(name), (value, pattern)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, value, pattern",
    [
        ("like_match_case_decoy", "a", "A"),
        ("like_match_nodotall_decoy", "a\nb", "a%b"),
        ("like_match_emptystar_decoy", "", "%"),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, value, pattern):
    assert lib(decoy)(value, pattern) is not acl.SPECS[SPEC].oracle(value, pattern)


@pytest.mark.timeout(15)
@pytest.mark.parametrize("name", impls(False) + impls(True))
def test_regression_like_match_many_stars_finish(name):
    # the demo measures decoys too: ".*a.*a.*a" backtracked for 2^n steps
    for args in acl.SPECS[SPEC].worst(128, None):
        assert lib(name)(*args) in (True, False)


# -- adversarial: many wildcards, long runs, random strings -------------------
def test_adversarial_random_strings_match_the_reference():
    import random

    rng = random.Random(7)
    for _ in range(400):
        value = "".join(rng.choice("abAB\n") for _ in range(rng.randint(0, 18)))
        pattern = "".join(rng.choice("abAB%_") for _ in range(rng.randint(0, 12)))
        expected = reference(value, pattern)
        for name in impls(False):
            assert lib(name)(value, pattern) is expected, (name, value, pattern)


# -- growth: the DP table is quadratic, the greedy walk is linear -------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("like_match_dp"), spec, [50, 100, 200])
    fast = acl.measure_growth(lib("like_match_greedy"), spec, [50, 100, 200])
    assert slow.slope > 1.5, slow
    assert fast.slope < 1.5, fast


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library like_match_greedy"
    assert out.exists()
    ns: dict = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)  # noqa: S102
    for value, pattern, want in HAND:
        assert ns["matches"](value, pattern) is want


# -- --prove: strings are outside the integer prover --------------------------
def test_prove_reports_unsupported_not_vacuous():
    pytest.importorskip("z3")
    domain = acl.SPECS[SPEC].proof_domain
    slow = lib("like_match_dp")
    assert acl.prove_equivalent(slow, lib("like_match_greedy"), domain, 3).status == "unsupported"
