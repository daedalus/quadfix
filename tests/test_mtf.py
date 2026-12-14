"""Tests for the mtf / unmtf problems: move-to-front encoding and its inverse."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

MTF = "mtf"
UNMTF = "unmtf"


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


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
@pytest.mark.parametrize("spec", [MTF, UNMTF])
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", [MTF, UNMTF])
def test_library_passes_and_decoys_fail(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    assert acl.oracle_mtf(b"") == b""
    # first sight of each value: the rank is its distance from the front
    assert acl.oracle_mtf(bytes([5, 5, 5, 5])) == bytes([5, 0, 0, 0])
    # 0 is already at the front; 1 is second, then moves ahead of 0
    assert acl.oracle_mtf(bytes([0, 1, 0])) == bytes([0, 1, 1])
    assert acl.oracle_unmtf(bytes([0, 1, 1])) == bytes([0, 1, 0])
    # the index selects from the recency order, not from the identity
    assert acl.oracle_unmtf(bytes([3, 0, 3])) == bytes([3, 3, 2])


def test_roundtrip_is_identity():
    rng = random.Random(7)
    for n in (0, 1, 2, 3, 17, 255, 256, 1000):
        r = bytes(rng.randrange(256) for _ in range(n))
        assert acl.oracle_unmtf(acl.oracle_mtf(r)) == r, n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("data", [b"", b"\x00", b"\xff", bytes(range(256)), b"\x00" * 300])
def test_mtf_edge_cases_match_oracle(data):
    expected = acl.oracle_mtf(data)
    for name in impls(MTF, False):
        assert acl.run_safe(lib(name), (data,)) == ("ok", expected), name


@pytest.mark.parametrize("data", [b"", b"\x00", b"\xff", b"\x00\xff\x00\xff"])
def test_unmtf_edge_cases_match_oracle(data):
    expected = acl.oracle_unmtf(data)
    for name in impls(UNMTF, False):
        assert acl.run_safe(lib(name), (data,)) == ("ok", expected), name


# -- falsification: each decoy is kept for a minimal counterexample ------------
def test_decoys_fail_on_their_counterexample():
    # the rank after the move is always 0
    assert lib("mtf_after_decoy")(b"\xff") == b"\x00" != acl.oracle_mtf(b"\xff")
    # the kept copy makes the alphabet grow: the second 0 selects the byte 1
    assert lib("unmtf_keep_decoy")(b"\x00\x01") == b"\x00\x00" != acl.oracle_unmtf(b"\x00\x01")


# -- adversarial: every value, repeated, at every distance from the front ------
@pytest.mark.parametrize("v", [0, 1, 127, 128, 254, 255])
def test_mtf_one_value_anywhere(v):
    data = bytes(range(256)) + bytes([v])
    expected = acl.oracle_mtf(data)
    for name in impls(MTF, False):
        assert lib(name)(data) == expected, (name, v)


@pytest.mark.parametrize("i", [0, 1, 127, 128, 254, 255])
def test_unmtf_one_index_anywhere(i):
    data = bytes(range(256)) + bytes([i])
    expected = acl.oracle_unmtf(data)
    for name in impls(UNMTF, False):
        assert lib(name)(data) == expected, (name, i)


# -- wiring: --run identifies it, measures it, rewrites it -----------------------
MTF_SOURCE = (
    "def recency(r):\n"
    "    alpha = list(range(256))\n"
    "    out = bytearray()\n"
    "    for b in r:\n"
    "        i = alpha.index(b)\n"
    "        out.append(i)\n"
    "        for j in range(i, 0, -1):\n"
    "            alpha[j] = alpha[j - 1]\n"
    "        alpha[0] = b\n"
    "    return bytes(out)\n"
)

UNMTF_SOURCE = (
    "def restore(r):\n"
    "    alpha = list(range(256))\n"
    "    out = bytearray()\n"
    "    for i in r:\n"
    "        b = alpha[i]\n"
    "        out.append(b)\n"
    "        for j in range(i, 0, -1):\n"
    "            alpha[j] = alpha[j - 1]\n"
    "        alpha[0] = b\n"
    "    return bytes(out)\n"
)


@pytest.mark.parametrize(
    "source, spec, origin",
    [(MTF_SOURCE, MTF, "library mtf_index"), (UNMTF_SOURCE, UNMTF, "library unmtf_pop")],
)
def test_run_identifies_and_rewrites(tmp_path, source, spec, origin):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", source, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == spec
    assert dyn["replacement"]["origin"] == origin
