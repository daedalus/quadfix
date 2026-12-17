"""Tests for four_sum_count: a table of pair sums instead of every quadruple."""

from __future__ import annotations

import argparse
import itertools
import random

import pytest

import quadfix.acl as acl

SPEC = "four_sum_count"
SURFACE = (
    "def zero_tuples(p, q, r, s):\n"
    "    count = 0\n"
    "    for w in p:\n"
    "        for x in q:\n"
    "            for y in r:\n"
    "                for z in s:\n"
    "                    if w + x + y + z == 0:\n"
    "                        count += 1\n"
    "    return count\n"
)


def reference(a, b, c, d):
    """Indices of every quadruple, summed by index (Rule 27)."""
    shape = (len(a), len(b), len(c), len(d))
    return sum(
        1 for i, j, k, m in itertools.product(*map(range, shape)) if a[i] + b[j] + c[k] + d[m] == 0
    )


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
    ([], [0], [0], [0], 0),
    ([0], [0], [0], [0], 1),
    ([1, -1], [0], [0], [-1, 1], 2),
    ([1, 2], [-2, -1], [-1, 2], [0, 2], 2),  # 1-2-1+2, 2-1-1+0
    ([0, 0], [0], [0], [0], 2),  # equal pair sums each count
    ([True], [-1], [0], [0], 1),
]


@pytest.mark.parametrize("a, b, c, d, want", HAND)
def test_values_by_hand(a, b, c, d, want):
    assert acl.SPECS[SPEC].oracle(a, b, c, d) == want
    assert reference(a, b, c, d) == want
    assert lib("foursum_pairs")(a, b, c, d) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # a set of pair sums counts each sum once, not once per pair
    assert lib("foursum_distinct_decoy")([0, 0], [0], [0], [0]) == 1
    assert reference([0, 0], [0], [0], [0]) == 2


# -- adversarial: floats keep the quadruple sums, huge ints, random lists ---
@pytest.mark.parametrize(
    "a, b, c, d",
    [
        ([0.1], [0.2], [-0.3], [0.0]),  # 0.1 + 0.2 - 0.3 != 0 in floats
        ([10**30], [-(10**30)], [5], [-5]),
        tuple([random.Random(i).randint(-4, 4) for _ in range(9)] for i in range(4)),
    ],
)
def test_adversarial_inputs(a, b, c, d):
    assert lib("foursum_pairs")(a, b, c, d) == reference(a, b, c, d)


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
    assert dyn["replacement"]["origin"] == "library foursum_pairs"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["zero_tuples"]([1, -1], [0], [0], [-1, 1]) == 2
