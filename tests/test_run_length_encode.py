"""Tests for run_length_encode: [[count, value], ...] runs of equal adjacent values."""

from __future__ import annotations

import argparse
from itertools import groupby

import pytest

import quadfix.acl as acl

SPEC = "run_length_encode"
# the rescan form the library replaces (the run recounted from its start)
SURFACE = (
    "def encode(a):\n"
    "    out = []\n"
    "    for i in range(len(a)):\n"
    "        x = a[i]\n"
    "        run = 1\n"
    "        j = i - 1\n"
    "        while j >= 0 and a[j] == x:\n"
    "            run += 1\n"
    "            j -= 1\n"
    "        if i == 0 or a[i - 1] != x:\n"
    "            out.append([run, x])\n"
    "        else:\n"
    "            out[-1][0] = run\n"
    "    return out\n"
)


def reference(a):
    """Groupby from the definition, independent of the oracle (Rule 27)."""
    return [[len(list(g)), x] for x, g in groupby(a)]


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
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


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


# -- hand values (Rule 27) ---------------------------------------------------
HAND = [
    ([], []),
    ([5], [[1, 5]]),
    ([1, 1, 1, 2, 3], [[3, 1], [1, 2], [1, 3]]),
    ([0, 1, 0], [[1, 0], [1, 1], [1, 0]]),  # runs do not merge across a gap
    ([-1, -1, 0], [[2, -1], [1, 0]]),
    ([True, 1], [[2, True]]),  # 1 == True: one run, like the oracle
]


@pytest.mark.parametrize("a, want", HAND)
def test_oracle_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(a) == want
    assert lib("rle_onepass")(a) == want


def test_unhashable_values_are_fine():
    # runs compare with ==, never hash
    assert lib("rle_onepass")([[0], [0], [1]]) == [[2, [0]], [1, [1]]]


# -- falsification: the decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    assert lib("rle_drop_last_decoy")([0]) == []
    assert reference([0]) == [[1, 0]]


# -- adversarial: one long run, strict alternation --------------------------
@pytest.mark.parametrize("a", [[0] * 200, [0, 1] * 100, [0] * 100 + [1] * 100])
def test_adversarial_inputs(a):
    assert lib("rle_onepass")(a) == reference(a)
    assert lib("rle_rescan")(a) == reference(a)


# -- wiring: --run identifies the surface form and ranks the linear impl ----
def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library rle_onepass"
