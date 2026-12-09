"""Tests for is_isomorphic: same pattern of equalities in both strings."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "is_isomorphic"
SOURCE_SCAN = (
    "def can(s, t):\n"
    "    if len(s) != len(t):\n"
    "        return False\n"
    "    n = len(s)\n"
    "    for i in range(n):\n"
    "        for j in range(n):\n"
    "            if (s[i] == s[j]) != (t[i] == t[j]):\n"
    "                return False\n"
    "    return True\n"
)
SOURCE_DICTS = (
    "def can(s, t):\n"
    "    if len(s) != len(t):\n"
    "        return False\n"
    "    s2t = {}\n"
    "    t2s = {}\n"
    "    for a, b in zip(s, t):\n"
    "        if a in s2t:\n"
    "            if s2t[a] != b:\n"
    "                return False\n"
    "        elif b in t2s:\n"
    "            return False\n"
    "        else:\n"
    "            s2t[a] = b\n"
    "            t2s[b] = a\n"
    "    return True\n"
)
SOURCE_BACKTRACK = (
    "def can(s, t):\n"
    "    if len(s) != len(t):\n"
    "        return False\n"
    "    n = len(s)\n"
    "    def rec(i, s2t, t2s):\n"
    "        if i == n:\n"
    "            return True\n"
    "        a, b = s[i], t[i]\n"
    "        if a in s2t:\n"
    "            return s2t[a] == b and rec(i + 1, s2t, t2s)\n"
    "        if b in t2s:\n"
    "            return False\n"
    "        s2t[a] = b\n"
    "        t2s[b] = a\n"
    "        ok = rec(i + 1, s2t, t2s)\n"
    "        del s2t[a]\n"
    "        del t2s[b]\n"
    "        return ok\n"
    "    return rec(0, {}, {})\n"
)
SURFACE = {
    "scan": SOURCE_SCAN,
    "dicts": SOURCE_DICTS,
    "backtrack": SOURCE_BACKTRACK,
}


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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
@pytest.mark.parametrize(
    "s, t, expected",
    [
        ("egg", "add", True),
        ("foo", "bar", False),
        ("paper", "title", True),
        ("ab", "aa", False),
        ("aa", "ab", False),
        ("abca", "xyzx", True),
        ("abca", "xyzz", False),
        ("", "", True),
        ("a", "b", True),
        ("ab", "a", False),  # length mismatch
        ("abc", "aba", False),  # c maps onto a's image
    ],
)
def test_oracle_values_by_hand(s, t, expected):
    assert acl.oracle_is_isomorphic(s, t) is expected


# -- edge cases (Rule 29): empty, singleton, all equal, repeated pattern -----
@pytest.mark.parametrize(
    "s, t, expected",
    [
        ("", "", True),
        ("x", "y", True),
        ("aaaa", "bbbb", True),  # all equal on both sides
        ("aaaa", "bbbc", False),
        ("abab", "xyxy", True),
        ("abab", "xyyx", False),
        ("aab", "aa", False),  # length mismatch
    ],
)
def test_edge_cases(s, t, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s, t)) == ("ok", expected), (name, s, t)


# -- falsification: the one-way-dict decoy is kept ------------------------------
def test_decoy_fails_on_its_counterexample():
    # one-way dict maps a->a and b->a without noticing the collision: True
    assert lib("is_isomorphic_one_way_decoy")("ab", "aa") is True
    assert acl.oracle_is_isomorphic("ab", "aa") is False


# -- wiring: --run identifies every user form ------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "can")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_scan_to_the_two_dicts(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SCAN, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library is_isomorphic_dicts"
    namespace = namespace_of(out.read_text())
    assert namespace["can"]("egg", "add") is True
    assert namespace["can"]("ab", "aa") is False
    assert namespace["can"]("", "") is True


# -- growth: pairwise scan is quadratic, the two dicts are linear ----------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("is_isomorphic_scan"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("is_isomorphic_dicts"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
