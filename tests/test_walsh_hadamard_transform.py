"""Tests for walsh_hadamard_transform: the Walsh spectrum by the butterfly."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "walsh_hadamard_transform"
SURFACE = (
    "def walsh(f):\n"
    "    n = len(f)\n"
    "    out = []\n"
    "    for a in range(n):\n"
    "        total = 0\n"
    "        for x in range(n):\n"
    "            if bin(a & x).count('1') & 1:\n"
    "                total -= f[x]\n"
    "            else:\n"
    "                total += f[x]\n"
    "        out.append(total)\n"
    "    return out\n"
)


def hadamard(size):
    """Sylvester's matrix by Kronecker doubling, H_2k = [[H, H], [H, -H]] (Rule 27)."""
    h = [[1]]
    while len(h) < size:
        h = [row + row for row in h] + [row + [-v for v in row] for row in h]
    return h


def reference(f):
    """Rows of the Hadamard matrix times f; its top-left n x n block for any n."""
    n = len(f)
    h = hadamard(max(n, 1))
    return [sum(h[a][x] * f[x] for x in range(n)) for a in range(n)]


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_control_reference_matches_itself():
    assert reference([1, 2, 3]) == reference([1, 2, 3])
    assert reference([1, 0]) != reference([0, 1])


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    ([], []),
    ([5], [5]),
    ([1, 0], [1, 1]),  # W[1] = f[0] - f[1]
    ([1, 2], [3, -1]),
    ([0, 0, 1], [1, 1, -1]),  # not a power of two: x = 2 has a & x = 2 only for a = 2
    ([1, 1, 1, 1], [4, 0, 0, 0]),  # constant: all weight at a = 0
    ([True, -1], [0, 2]),  # 1 == True
]


@pytest.mark.parametrize(("f", "want"), HAND)
def test_values_by_hand(f, want):
    assert reference(f) == want
    assert acl.SPECS[SPEC].oracle(f) == want
    assert lib("wht_butterfly")(f) == want


def test_floats_keep_the_scan_order():
    # the butterfly adds in another order: floats take the scan
    f = [0.1, 0.2, 0.3, 1e16, -1e16]
    assert lib("wht_butterfly")(f) == acl.SPECS[SPEC].oracle(f)


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the difference taken the other way round
    assert lib("wht_sign_decoy")([1, 0]) == [1, -1]
    assert reference([1, 0]) == [1, 1]
    # a partner past the end is skipped instead of padded with zero
    assert lib("wht_no_pad_decoy")([0, 0, 1]) == [1, 0, -1]
    assert reference([0, 0, 1]) == [1, 1, -1]


# -- adversarial: powers of two, +-1 vectors, non powers, the AES S-box ------
def aes_sbox():
    """AES S-box from the field: inverse in GF(2^8) mod 0x11b, then the affine map."""

    def mul(x, y):
        p = 0
        while y:
            p ^= x if y & 1 else 0
            x = (x << 1) ^ (0x11B if x & 0x80 else 0)
            y >>= 1
        return p

    inv = [0] * 256
    for a in range(1, 256):
        inv[a] = next(b for b in range(1, 256) if mul(a, b) == 1)
    out = []
    for v in inv:
        s = v
        for _ in range(4):
            v = ((v << 1) | (v >> 7)) & 0xFF
            s ^= v
        out.append(s ^ 0x63)
    return out


def test_adversarial_aes_component_spectrum():
    # textbook: every nonzero component of the AES S-box has max |W| = 32 (NL 112)
    sbox = aes_sbox()
    f = [1 - 2 * (s & 1) for s in sbox]
    w = lib("wht_butterfly")(f)
    assert w == reference(f)
    assert max(abs(v) for v in w) == 32


@pytest.mark.parametrize(
    "f",
    [
        list(range(16)),
        [1] * 32,
        [(-1) ** i * i for i in range(64)],
        list(range(100)),  # not a power of two
        [-5, -5, 7],
    ],
)
def test_adversarial_inputs(f):
    assert lib("wht_butterfly")(f) == reference(f)


def test_growth_butterfly_beats_the_scan():
    spec = acl.SPECS[SPEC]
    slow = acl.measure_growth(lib("wht_scan"), spec, [64, 128, 256])
    fast = acl.measure_growth(lib("wht_butterfly"), spec, [64, 128, 256])
    assert slow.slope > 1.8
    assert fast.slope < 1.5


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[125, 250, 500],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library wht_butterfly"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["walsh"]([1, 2, 3, 4]) == reference([1, 2, 3, 4])
