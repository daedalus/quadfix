"""Tests for the min_window problem: shortest window of s holding every character of t."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "min_window"
NAN = acl.NAN
SOURCE = (
    "def window(s, t):\n"
    "    for width in range(len(t), len(s) + 1):\n"
    "        for i in range(len(s) - width + 1):\n"
    "            w = s[i : i + width]\n"
    "            if all(w.count(c) >= t.count(c) for c in set(t)):\n"
    "                return w\n"
    "    return ''\n"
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


def oracle(*args):
    return acl.oracle_min_window(*[list(a) if isinstance(a, list) else a for a in args])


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
def test_oracle_values_by_hand():
    assert oracle("ADOBECODEBANC", "ABC") == "BANC"
    assert oracle("a", "a") == "a"
    assert oracle("a", "aa") == ""  # multiplicity counts
    assert oracle("ab", "") == ""
    assert oracle("abab", "ab") == "ab"  # leftmost on a tie


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "args",
    [
        ("", ""),
        ("", "a"),
        ("a", ""),
        ("a", "a"),
        ("aa", "aa"),
        ("ab", "ba"),
        ("abc", "d"),
        ("aab", "b"),
        ("a" * 40, "a" * 40),
    ],
)
def test_edge_cases_match_oracle(args):
    expected = oracle(*args)
    assert oracle(*args) == expected  # control
    for name in impls(False):
        got = acl.run_safe(lib(name), args)
        assert got == ("ok", expected), (name, args)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        args = ("abcabc", "cab")
        before = [list(a) if isinstance(a, list) else a for a in args]
        lib(name)(*args)
        assert list(args) == before, name


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "decoy, args",
    [
        ("window_noshrink_decoy", ("ab", "b")),
        ("window_record_after_decoy", ("a", "a")),
    ],
)
def test_decoys_fail_on_their_counterexample(decoy, args):
    assert acl.run_safe(lib(decoy), args) != ("ok", oracle(*args))


# -- adversarial: shapes where the tricky step decides -----------------------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    for args in [
        ("ab" * (n // 2), "ab" * (n // 4)),
        ("a" * n, "a" * (n // 2)),
        ("b" + "a" * n, "ab"),
        ("a" * n + "b", "ba"),
    ]:
        expected = oracle(*args)
        for name in impls(False):
            assert acl.run_safe(lib(name), args) == ("ok", expected), (name, n)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    ns = {}
    exec(compile(out.read_text(), "fast.py", "exec"), ns)
    for args in [("ADOBECODEBANC", "ABC"), ("a", "aa"), ("abab", "ab")]:
        assert ns["window"](*[list(a) if isinstance(a, list) else a for a in args]) == oracle(*args)


def test_replacement_is_faster_on_a_long_input():
    args = ("ab" * 400, "ab" * 200 + "c")
    slow, fast = lib("window_all_widths"), lib("window_sliding")
    t0 = time.perf_counter()
    expected = slow(*[list(a) if isinstance(a, list) else a for a in args])
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*[list(a) if isinstance(a, list) else a for a in args])
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
