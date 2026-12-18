"""Tests for celebrity: one elimination pass instead of checking every candidate."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl

SPEC = "celebrity"
SURFACE = (
    "def find(m):\n"
    "    n = len(m)\n"
    "    for c in range(n):\n"
    "        ok = True\n"
    "        for j in range(n):\n"
    "            if j != c and (m[c][j] or not m[j][c]):\n"
    "                ok = False\n"
    "                break\n"
    "        if ok:\n"
    "            return c\n"
    "    return -1\n"
)


def reference(knows):
    """In-degree n - 1 and out-degree 0, off the diagonal (Rule 27)."""
    n = len(knows)
    hits = [
        c
        for c in range(n)
        if sum(1 for j in range(n) if j != c and knows[j][c]) == n - 1
        and sum(1 for j in range(n) if j != c and knows[c][j]) == 0
    ]
    return hits[0] if hits else -1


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
    ([], -1),
    ([[0]], 0),  # alone: nobody else to know
    ([[1]], 0),  # the diagonal is ignored
    ([[0, 0], [1, 0]], 0),
    ([[0, 1], [1, 0]], -1),  # each knows the other
    ([[0, 0], [0, 0]], -1),  # nobody known
    ([[0, 1, 1], [0, 0, 0], [1, 1, 0]], 1),
]


@pytest.mark.parametrize("knows, want", HAND)
def test_values_by_hand(knows, want):
    assert acl.SPECS[SPEC].oracle(knows) == want
    assert reference(knows) == want
    assert lib("celeb_eliminate")(knows) == want


# -- falsification: minimal counterexample -----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the elimination survivor is returned without the verification pass
    assert lib("celeb_noverify_decoy")([[0, 0], [0, 0]]) == 0
    assert reference([[0, 0], [0, 0]]) == -1


# -- adversarial: truthy non-bools, a planted and a broken celebrity --------
def test_adversarial_inputs():
    rng = random.Random(8)
    n = 40
    knows = [[rng.choice(("", "x", 0, 2, None, [1])) for _ in range(n)] for _ in range(n)]
    for j in range(n):
        knows[17][j] = 0
        knows[j][17] = j != 17
    assert lib("celeb_eliminate")(knows) == reference(knows) == 17
    knows[39][17] = []
    assert lib("celeb_eliminate")(knows) == reference(knows) == -1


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
    assert dyn["replacement"]["origin"] == "library celeb_eliminate"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["find"]([[0, 0], [1, 0]]) == 0
