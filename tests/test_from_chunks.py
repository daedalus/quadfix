"""Tests for the from_chunks problem: little-endian base-10 chunks to an integer.

The Horner fold multiplies the whole growing accumulator at every chunk, so its
big-int work is quadratic in the number of chunks; splitting the list in half
keeps the operands small.
"""

from __future__ import annotations

import argparse

import pytest
from timing import race

import quadfix.acl as acl

SPEC = "from_chunks"
SOURCE = (
    "def number(chunks):\n"
    "    result = 0\n"
    "    for digit in reversed(chunks):\n"
    "        result = result * 10 + digit\n"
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
        # past the crossover (~2k chunks) the fold's accumulator work shows
        time_sizes=[2000, 4000, 8000, 16000],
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


# -- oracle by hand, from the definition sum chunks[i] * 10**i ----------------
def test_oracle_values_by_hand():
    assert acl.oracle_from_chunks([]) == 0
    assert acl.oracle_from_chunks([7]) == 7
    assert acl.oracle_from_chunks([1, 2, 3]) == 321  # 1 + 20 + 300
    assert acl.oracle_from_chunks([0, 0, 1]) == 100  # leading zeros cost nothing
    assert acl.oracle_from_chunks([12, 3]) == 42  # chunks above the base add up


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "chunks",
    [[], [0], [1], [True], [0, 0], [9, 9, 9], [1, True, 0], [-1, 2], [10**6, -(10**6)]],
)
def test_edge_cases_match_oracle(chunks):
    expected = acl.oracle_from_chunks(chunks)
    for name in impls(False):
        assert acl.run_safe(lib(name), (list(chunks),)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # most significant chunk first: [0, 1] is 1, not 10
    assert lib("chunks_msb_decoy")([0, 1]) != acl.oracle_from_chunks([0, 1])
    # the high half's length as exponent: odd lengths shift one place too far
    assert lib("chunks_shift_decoy")([0, 0, 1]) != acl.oracle_from_chunks([0, 0, 1])


# -- adversarial: every length, odd splits, chunks above the base ---------------
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 5, 17, 64, 1000])
def test_every_length_agrees(n):
    chunks = [(i * 7) % 10 for i in range(n)]
    expected = acl.oracle_from_chunks(chunks)
    for name in impls(False):
        assert lib(name)(list(chunks)) == expected, (name, n)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library chunks_divide"
    assert out.exists()


def test_rewrite_is_equivalent(tmp_path):
    out = tmp_path / "fast.py"
    acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    namespace = {}
    exec(out.read_text(), namespace)  # noqa: S102 - the tool's own rewrite
    fast = namespace["number"]
    for chunks in ([], [1], [1, 2, 3], [0, 0, 1], [12, -3, 0, 4], [9] * 500):
        assert fast(list(chunks)) == acl.oracle_from_chunks(chunks), chunks


# -- the speedup is real: the replacement is faster on the worst case -----------
def test_replacement_is_faster_on_many_chunks():
    chunks = list(range(10)) * 2000  # 20000 chunks: the big-int work dominates
    slow, fast = lib("chunks_fold"), lib("chunks_divide")
    expected, got, t_slow, t_fast = race(lambda: slow(chunks), lambda: fast(chunks))
    assert got == expected
    assert t_fast < t_slow
