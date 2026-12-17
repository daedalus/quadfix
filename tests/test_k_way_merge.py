"""Tests for k_way_merge: k sorted lists merged by a heap instead of a head scan."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "k_way_merge"
SURFACE = (
    "def merge_rows(rows):\n"
    "    heads = [0] * len(rows)\n"
    "    out = []\n"
    "    while True:\n"
    "        best = None\n"
    "        for j, row in enumerate(rows):\n"
    "            if heads[j] < len(row) and (\n"
    "                best is None or row[heads[j]] < rows[best][heads[best]]\n"
    "            ):\n"
    "                best = j\n"
    "        if best is None:\n"
    "            return out\n"
    "        out.append(rows[best][heads[best]])\n"
    "        heads[best] += 1\n"
)


def reference(rows):
    """Concatenate then sort, independent of the oracle (Rule 27)."""
    out = []
    for row in rows:
        out.extend(row)
    return sorted(out)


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
    [[1], [2]],
    [[1, 3], [2]],
    [[1, 2], [1, 3]],  # ties: row order, as sorted() is stable
    [[], [1], []],
    [[5]],
]


@pytest.mark.parametrize("rows", HAND)
def test_values_by_hand(rows):
    want = sorted(x for row in rows for x in row)
    assert acl.SPECS[SPEC].oracle(rows) == want
    assert reference(rows) == want
    assert lib("kway_heap")(rows) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # stops as soon as one list is exhausted, dropping the rest
    assert lib("kway_stop_decoy")([[0], [1, 2]]) == [0]
    assert reference([[0], [1, 2]]) == [0, 1, 2]
    # the empty row reaches the heap init and raises
    with pytest.raises(IndexError):
        lib("kway_emptyrow_decoy")([[], [1]])


# -- adversarial: one long row, many ties, empty rows everywhere, long input --
@pytest.mark.parametrize(
    "rows",
    [
        [list(range(100))],
        [[0] * 50, [0] * 50],
        [[], [], [1, 2], [], [0]],
        [[i, i + 100] for i in range(100)],
    ],
)
def test_adversarial_inputs(rows):
    assert lib("kway_heap")(rows) == reference(rows)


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
    assert dyn["replacement"]["origin"] == "library kway_heap"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["merge_rows"]([[1, 3], [2]]) == [1, 2, 3]
