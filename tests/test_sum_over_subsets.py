"""Tests for sum_over_subsets: the subset-sum (zeta) transform by one pass per bit."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl

SPEC = "sum_over_subsets"
SURFACE = (
    "def sos(weights):\n"
    "    n = len(weights)\n"
    "    out = []\n"
    "    for mask in range(n):\n"
    "        total = 0\n"
    "        sub = mask\n"
    "        while True:\n"
    "            total += weights[sub]\n"
    "            if sub == 0:\n"
    "                break\n"
    "            sub = (sub - 1) & mask\n"
    "        out.append(total)\n"
    "    return out\n"
)


def reference(weights):
    """Every subset of every mask by itertools over bit positions (Rule 27)."""
    n = len(weights)
    out = []
    for mask in range(n):
        bits = [b for b in range(n.bit_length()) if mask >> b & 1]
        total = 0
        for size in range(len(bits) + 1):
            for picked in itertools.combinations(bits, size):
                sub = 0
                for b in picked:
                    sub |= 1 << b
                total += weights[sub]
        out.append(total)
    return out


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def impls(decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == SPEC and d == decoy]


# -- control first: the oracle against itself must pass (Rule 19) -----------
def test_control_the_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


HAND = [
    [],
    [1],
    [1, 2],  # f[01] = a[0] + a[1]
    [1, 2, 3, 4],  # f[11] = every index
    [1, 1, 1],  # not a power of two: still every submask
    [-1, 2, -3, 4],
]


@pytest.mark.parametrize("weights", HAND)
def test_values_by_hand(weights):
    want = reference(weights)
    assert acl.SPECS[SPEC].oracle(weights) == want
    assert lib("sos_dp")(weights) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the update runs from the mask into its submask: a superset sum
    assert lib("sos_superset_decoy")([0, 1]) == [1, 1]
    assert reference([0, 1]) == [0, 1]
    # reads the original weights instead of the updated table: one bit of help only
    assert lib("sos_original_decoy")([1, 1, 1, 1]) == [1, 2, 2, 3]
    assert reference([1, 1, 1, 1]) == [1, 2, 2, 4]


# -- adversarial: powers of two, all ones, a long list ------------------------
@pytest.mark.parametrize(
    "weights",
    [
        list(range(16)),
        [1] * 32,
        [(-1) ** i * i for i in range(64)],
        list(range(100)),  # not a power of two
    ],
)
def test_adversarial_inputs(weights):
    assert lib("sos_dp")(weights) == reference(weights)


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
    assert dyn["replacement"]["origin"] == "library sos_dp"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["sos"]([1, 2, 3, 4]) == [1, 3, 4, 10]
