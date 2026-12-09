"""Tests for word_break: can s be segmented into dictionary words?"""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "word_break"
SOURCE_RECURSIVE = (
    "def can_break(s, words):\n"
    "    if len(s) == 0:\n"
    "        return False\n"
    "    if s in words:\n"
    "        return True\n"
    "    for w in words:\n"
    "        if s.startswith(w) and can_break(s[len(w):], words):\n"
    "            return True\n"
    "    return False\n"
)
SOURCE_REACHABLE = (
    "def can_break(s, words):\n"
    "    n = len(s)\n"
    "    reach = {0}\n"
    "    for i in range(n):\n"
    "        if i in reach:\n"
    "            for w in words:\n"
    "                if s.startswith(w, i):\n"
    "                    reach.add(i + len(w))\n"
    "    return n > 0 and n in reach\n"
)
SOURCE_SPLIT = (
    "def can_break(s, words):\n"
    "    n = len(s)\n"
    "    ok = [False] * (n + 1)\n"
    "    ok[0] = True\n"
    "    for j in range(1, n + 1):\n"
    "        for i in range(j):\n"
    "            if ok[i] and s[i:j] in words:\n"
    "                ok[j] = True\n"
    "                break\n"
    "    return ok[n] and n > 0\n"
)
SURFACE = {
    "recursive": SOURCE_RECURSIVE,
    "reachable": SOURCE_REACHABLE,
    "split": SOURCE_SPLIT,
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
    "s, words, expected",
    [
        ("", ["a"], False),  # no positive-length segmentation of ""
        ("a", [], False),
        ("a", ["a"], True),
        ("aaaa", ["aaa", "aa"], True),  # aa + aa beats aaa + stuck
        ("applepenapple", ["apple", "pen"], True),
        ("catsandog", ["cats", "dog", "sand", "and", "cat"], False),
        ("cars", ["car", "ca", "rs"], True),
        ("abc", ["ab", "c"], True),
        ("abc", ["abcd"], False),
        ("aaaa", ["a"], True),  # reuse is allowed
    ],
)
def test_oracle_values_by_hand(s, words, expected):
    assert acl.oracle_word_break(s, words) is expected


# -- edge cases (Rule 29): empty string, empty dictionary, duplicates ----------
@pytest.mark.parametrize(
    "s, words, expected",
    [
        ("", [], False),
        ("", ["a"], False),
        ("a", [], False),
        ("aa", ["a", "a"], True),  # duplicate dictionary entries
        ("ab", ["a", "b"], True),
        ("ab", ["ba"], False),
        ("aaaa", ["aaa", "aa"], True),
    ],
)
def test_edge_cases(s, words, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (s, words)) == ("ok", expected), (name, s, words)


# -- falsification: the longest-first greedy decoy is kept ---------------------
def test_decoy_fails_on_its_counterexample():
    # longest-first takes "aaa" and strands the last "a": False, not True
    assert lib("word_break_longest_decoy")("aaaa", ["aaa", "aa"]) is False
    assert acl.oracle_word_break("aaaa", ["aaa", "aa"]) is True


def test_spec_cases_stay_in_domain():
    # every dictionary word is a non-empty string over {a, b} (exhaustive+random)
    ex, rd = acl.SPECS[SPEC].cases()
    for args, _expected in ex:
        _s, words = args
        assert all(isinstance(w, str) and len(w) > 0 for w in words)
    for args, _expected in rd:
        _s, words = args
        assert all(isinstance(w, str) and len(w) > 0 for w in words)


# -- wiring: --run identifies every user form -------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_split_dp_to_the_reachable_dp(tmp_path):
    # the slice recursion is identified too, but its quadratic work hides in
    # C-level slice copies, so --rewrite withholds it as not measurably
    # faster; the split DP is quadratic in counted lines and is rewritten
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_SPLIT, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library word_break_dp"
    namespace = namespace_of(out.read_text())
    assert namespace["can_break"]("aaaa", ["aaa", "aa"]) is True
    assert namespace["can_break"]("", ["a"]) is False
    assert namespace["can_break"]("catsandog", ["cats", "dog", "sand", "and", "cat"]) is False


# -- growth: try-all recursion is quadratic on the worst shape, DP linear -------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("word_break_rec"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("word_break_dp"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
