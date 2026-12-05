"""Tests for the ascii_valid problem: is every byte of a buffer below 0x80?"""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "ascii_valid"
SOURCE = (
    "def is_plain(data):\n"
    "    for b in data:\n"
    "        if b >= 128:\n"
    "            return False\n"
    "    return True\n"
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


# -- oracle by hand, from the definition (strict US-ASCII: high bit clear) ----
def test_oracle_values_by_hand():
    assert acl.oracle_ascii_valid(b"") is True
    assert acl.oracle_ascii_valid(b"abc\x00\x7f") is True  # 0x7F is the last ASCII byte
    assert acl.oracle_ascii_valid(b"abc\x80") is False  # 0x80 is the first non-ASCII byte
    assert acl.oracle_ascii_valid(b"\xff") is False


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "data",
    [b"", b"a", b"\x7f", b"\x80", b"\xff", b"\x80\x80", b"a" * 17 + b"\x80", b"\x80" + b"a" * 17],
)
def test_edge_cases_match_oracle(data):
    expected = acl.oracle_ascii_valid(data)
    for name in impls(False):
        assert acl.run_safe(lib(name), (data,)) == ("ok", expected), name


def test_replacement_accepts_bytearray_and_memoryview():
    fast = lib("ascii_isascii")
    assert fast(bytearray(b"ab")) is True and fast(bytearray(b"a\x80")) is False
    assert fast(memoryview(b"ab")) is True and fast(memoryview(b"a\x80")) is False


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # `max(...) <= 0x80` admits the first non-ASCII byte
    assert lib("ascii_off_by_one_decoy")(b"\x80") != acl.oracle_ascii_valid(b"\x80")
    # xor-folding cancels a pair of equal high bytes
    assert lib("ascii_xor_decoy")(b"\x80\x80") != acl.oracle_ascii_valid(b"\x80\x80")


# -- adversarial: a high byte at any position, in any run of ASCII ---------------
@pytest.mark.parametrize("n", [1, 2, 7, 8, 9, 15, 16, 17, 63, 64, 65])
def test_one_high_byte_anywhere_is_caught(n):
    for i in range(n):
        data = bytearray(b"a" * n)
        data[i] = 0x80
        for name in impls(False):
            assert lib(name)(bytes(data)) is False, (name, n, i)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library ascii_isascii"
    assert "isascii" in out.read_text()
