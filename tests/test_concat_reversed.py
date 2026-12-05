"""Tests for the concat_reversed problem: chunks joined last to first.

The Haskell `foldr (flip (++)) [] xs` is `xN ++ ... ++ x2 ++ x1`, but each `++`
copies its whole left operand, so the left-nested chain is quadratic.
"""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "concat_reversed"
SOURCE = (
    "def join_back(chunks):\n"
    "    acc = []\n"
    "    for c in chunks:\n"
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


# -- oracle by hand, from the definition xN ++ ... ++ x1 ----------------------
def test_oracle_values_by_hand():
    assert acl.oracle_concat_reversed([]) == []
    assert acl.oracle_concat_reversed([[1, 2]]) == [1, 2]
    assert acl.oracle_concat_reversed([[1, 2], [3], [4, 5]]) == [4, 5, 3, 1, 2]
    assert acl.oracle_concat_reversed([[], [7], []]) == [7]


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "chunks",
    [[], [[]], [[], []], [[1]], [[1], [2]], [[1, 1], [1]], [[True], [1], [1.0]], [["a"], [[0]]]],
)
def test_edge_cases_match_oracle(chunks):
    expected = acl.oracle_concat_reversed([list(c) for c in chunks])
    for name in impls(False):
        got = acl.run_safe(lib(name), ([list(c) for c in chunks],))
        assert got == ("ok", expected), name


def test_replacements_do_not_mutate_or_alias_the_input():
    for name in impls(False):
        chunks = [[1, 2], [3]]
        out = lib(name)(chunks)
        assert chunks == [[1, 2], [3]], name
        out.append(99)
        assert chunks == [[1, 2], [3]], name  # the result is a new list


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    two = [[1, 2], [3]]
    want = acl.oracle_concat_reversed(two)
    # forward order is `x1 ++ x2 ++ ...`: the chunks are not reversed
    assert lib("concat_forward_decoy")(two) != want
    # reversing the flattened list also reverses inside each chunk
    assert lib("concat_flat_reverse_decoy")(two) != want
    # dropping the first chunk is an off-by-one on the reversed walk
    assert lib("concat_drop_first_decoy")([[1], [2]]) != acl.oracle_concat_reversed([[1], [2]])


# -- adversarial: empty chunks anywhere, singleton chunks, one big chunk -----------
@pytest.mark.parametrize("n", [1, 2, 3, 10, 65])
def test_empty_chunks_anywhere(n):
    for hole in range(n):
        chunks = [[i] for i in range(n)]
        chunks[hole] = []
        expected = [i for i in reversed(range(n)) if i != hole]
        for name in impls(False):
            assert lib(name)([list(c) for c in chunks]) == expected, (name, n, hole)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()


# -- the speedup is real: the replacement is never slower on the worst case --------
def test_replacement_is_faster_on_many_chunks():
    chunks = [[i] for i in range(4000)]
    slow, fast = lib("concat_prepend_scan"), lib("concat_reversed_extend")
    t0 = time.perf_counter()
    expected = slow(chunks)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(chunks)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


# -- soundness (Rule 15): --prove covers integer lists, this spec takes lists of lists --
def test_regression_prove_is_not_vacuous_on_nested_lists():
    pytest.importorskip("z3")
    proof = acl.prove_equivalent(
        lib("concat_prepend_scan"), lib("concat_reversed_extend"), acl.SPECS[SPEC].proof_domain, 3
    )
    # over integer lists both raise TypeError on every non-empty input: equal, but proves nothing
    assert proof.status == "unsupported"
    assert "list" in proof.reason


def test_regression_prove_flag_does_not_claim_equivalence(tmp_path):
    pytest.importorskip("z3")
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out), prove=3))
    proof_text = str(report["rewrites"])
    assert "EQUIVALENT" not in proof_text
