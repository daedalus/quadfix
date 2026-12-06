"""Tests for the prepend_build problem: a string built by prepending each piece in turn.

`acc = c + acc` copies the whole accumulator on every step, and `parts.insert(0, c)` shifts
the whole list: both are quadratic. The result is x_n + ... + x_1.
"""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "prepend_build"
SOURCE = (
    "def build_back(pieces):\n"
    '    acc = ""\n'
    "    for c in pieces:\n"
    "        acc = c + acc\n"
    "    return acc\n"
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


# -- oracle by hand, from the definition x_n + ... + x_1 -----------------------
def test_oracle_values_by_hand():
    assert acl.oracle_prepend_build(["ab", "c", "de"]) == "decab"
    assert acl.oracle_prepend_build(["x"]) == "x"
    assert acl.oracle_prepend_build([]) == ""
    assert acl.oracle_prepend_build(["", "a", ""]) == "a"
    assert acl.oracle_prepend_build(["ab", "ab"]) == "abab"


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "pieces",
    [
        [],
        [""],
        ["", ""],
        ["a"],
        ["a", "a", "a"],
        ["ab", "c"],
        ["é", "ß", "😀"],
        [1],  # not a string: every implementation raises the same error
        ["a", 1],
        [None],
    ],
)
def test_edge_cases_match_oracle(pieces):
    expected = acl.run_safe(acl.SPECS[SPEC].oracle, (list(pieces),))
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(pieces),)) == expected, (name, pieces)


def test_replacements_do_not_mutate_the_input():
    for name in impls(False):
        pieces = ["ab", "c"]
        lib(name)(pieces)
        assert pieces == ["ab", "c"], name


def test_replacements_accept_a_one_shot_iterator():
    for name in impls(False):
        assert lib(name)(iter(["ab", "c", "de"])) == "decab", name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # appended without the final reverse: the pieces come out first to last
    assert lib("prepend_forward_decoy")(["a", "b"]) != acl.oracle_prepend_build(["a", "b"])
    # reversing the joined text also reverses the characters inside each piece
    assert lib("prepend_chars_decoy")(["ab"]) != acl.oracle_prepend_build(["ab"])


# -- adversarial: empty pieces anywhere, long pieces, many one-character pieces --
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65])
def test_empty_pieces_anywhere(n):
    for hole in range(n):
        pieces = [chr(97 + i % 26) * (1 + i % 3) for i in range(n)]
        pieces[hole] = ""
        expected = "".join(reversed(pieces))
        for name in impls(False):
            assert lib(name)(list(pieces)) == expected, (name, n, hole)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()


# -- the speedup is real: the replacement is never slower on the worst case --------
def test_replacement_is_faster_on_many_pieces():
    pieces = ["x" * 16] * 4000
    slow, fast = lib("prepend_concat"), lib("prepend_append_reverse")
    t0 = time.perf_counter()
    expected = slow(list(pieces))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(list(pieces))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
