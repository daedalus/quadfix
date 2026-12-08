"""Tests for the z_array problem: for each position, the longest prefix of the
text that matches the text starting there (0 at position 0)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "z_array"
SOURCE = (
    "def z_values(s):\n"
    "    result = [0] * len(s)\n"
    "    for i in range(1, len(s)):\n"
    "        k = 0\n"
    "        while i + k < len(s) and s[k] == s[i + k]:\n"
    "            k += 1\n"
    "        result[i] = k\n"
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
    assert acl.oracle_z_array("aaaa") == [0, 3, 2, 1]
    assert acl.oracle_z_array("abcabc") == [0, 0, 0, 3, 0, 0]
    assert acl.oracle_z_array("aabcaabxaa") == [0, 1, 0, 0, 3, 1, 0, 0, 2, 1]
    assert acl.oracle_z_array("ab") == [0, 0]
    assert acl.oracle_z_array("a") == [0]
    assert acl.oracle_z_array("") == []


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
        "abcababcab",
        "aaaaabaaaaa",
        "héllo",
        "aabcaabxaa",
    ],
)
def test_edge_cases_match_oracle(s):
    expected = acl.oracle_z_array(s)
    for name in impls(False):
        assert acl.run_safe(lib(name), (s,)) == ("ok", expected), (name, s)


def test_non_str_input_matches_oracle():
    seq = [1, 2, 1, 2, 1, 2]
    expected = acl.oracle_z_array(seq)
    assert expected == [0, 0, 4, 0, 2, 0]  # control
    for name in impls(False):
        assert lib(name)(seq) == expected, name


# -- falsification: the decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # the mirror seed is not capped by the box end: z[2] copies z[0..] past the text
    assert lib("z_nocap_decoy")("aaa") != acl.oracle_z_array("aaa")


# -- adversarial: uniform text, where the naive scan re-compares everything ---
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
        expected = acl.oracle_z_array(s)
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
    assert namespace["z_values"]("aabcaabxaa") == [0, 1, 0, 0, 3, 1, 0, 0, 2, 1]


def test_replacement_is_faster_on_a_long_input():
    args = ("a" * 3000,)
    slow, fast = lib("z_naive"), lib("z_function")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("z_function"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
