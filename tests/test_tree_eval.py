"""Tests for tree_eval: root value of a full binary tree in heap order."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "tree_eval"
SOURCE_RECURSIVE = (
    "def root(leaves, tables):\n"
    "    internal = len(tables)\n"
    "    def value(i):\n"
    "        if i >= internal:\n"
    "            return leaves[i - internal]\n"
    "        if value(2 * i + 1) is None or value(2 * i + 2) is None:\n"
    "            return None\n"
    "        return tables[i][value(2 * i + 1)][value(2 * i + 2)]\n"
    "    return value(0)\n"
)
SOURCE_ARRAY = (
    "def root(leaves, tables):\n"
    "    internal = len(tables)\n"
    "    values = [0] * internal + list(leaves)\n"
    "    for i in range(internal - 1, -1, -1):\n"
    "        values[i] = tables[i][values[2 * i + 1]][values[2 * i + 2]]\n"
    "    return values[0]\n"
)
SURFACE = {"recursive": SOURCE_RECURSIVE, "array": SOURCE_ARRAY}
XOR = [[0, 1], [1, 0]]
AND = [[0, 0], [0, 1]]
LEFT = [[0, 0], [1, 1]]  # result is the left value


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def reduce_levels(leaves, tables):
    # independent of the heap-index recursion: pair neighbours level by level,
    # taking each level's tables from the end of the table list backwards
    values = list(leaves)
    end = len(tables)
    while len(values) > 1:
        count = len(values) // 2
        level = tables[end - count : end]
        values = [level[j][values[2 * j]][values[2 * j + 1]] for j in range(count)]
        end -= count
    return values[0]


# -- control first: the oracle against itself must pass (Rule 19) -------------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) -----------------------------
@pytest.mark.parametrize(
    "leaves, tables, expected",
    [
        ([1], [], 1),  # a single leaf is the root
        ([0, 1], [XOR], 1),
        ([1, 1], [XOR], 0),
        ([0, 1], [LEFT], 0),  # left value, not right
        ([1, 0], [LEFT], 1),
        ([1, 1, 0, 1], [AND, XOR, XOR], 0),  # (1 xor 1) and (0 xor 1) = 0 and 1
        ([1, 1, 1, 1], [XOR, AND, AND], 0),  # (1 and 1) xor (1 and 1)
    ],
)
def test_oracle_values_by_hand(leaves, tables, expected):
    assert acl.oracle_tree_eval(leaves, tables) == expected


@pytest.mark.parametrize("k", [2, 3])
def test_oracle_matches_level_reduction(k):
    rng = __import__("random").Random(7)
    for height in range(0, 4):
        count = 1 << height
        leaves = [rng.randrange(k) for _ in range(count)]
        tables = [
            [[rng.randrange(k) for _ in range(k)] for _ in range(k)] for _ in range(count - 1)
        ]
        assert acl.oracle_tree_eval(leaves, tables) == reduce_levels(leaves, tables)


# -- edge cases (Rule 29): one leaf, k = 1, bool leaves, equal leaves ----------
@pytest.mark.parametrize("name", ["tree_eval_recheck", "tree_eval_bottom_up"])
def test_edge_cases(name):
    fn = lib(name)
    assert acl.run_safe(fn, ([3], [])) == ("ok", 3)
    assert acl.run_safe(fn, ([0, 0], [[[0]]])) == ("ok", 0)  # k = 1 table [[0]]
    assert acl.run_safe(fn, ([True, False], [XOR])) == ("ok", 1)  # bools index
    assert acl.run_safe(fn, ([1, 1, 1, 1], [XOR, XOR, XOR])) == ("ok", 0)


# -- falsification: each decoy is kept for a reason ----------------------------
def test_decoys_fail_on_their_counterexamples():
    assert lib("tree_eval_swapped_decoy")([0, 1], [LEFT]) == 1
    assert acl.oracle_tree_eval([0, 1], [LEFT]) == 0
    # the two lower nodes use XOR and LEFT, the decoy uses XOR for both
    leaves, tables = [0, 0, 1, 1], [XOR, XOR, LEFT]
    assert acl.oracle_tree_eval(leaves, tables) == 1
    assert lib("tree_eval_level_table_decoy")(leaves, tables) == 0


# -- adversarial: deep, wide-alphabet tree agrees across every implementation ---
def test_deep_tree_all_impls_agree():
    rng = __import__("random").Random(11)
    k, count = 5, 64
    leaves = [rng.randrange(k) for _ in range(count)]
    tables = [[[rng.randrange(k) for _ in range(k)] for _ in range(k)] for _ in range(count - 1)]
    expected = reduce_levels(leaves, tables)
    for name in impls(False):
        assert lib(name)(leaves, tables) == expected, name


# -- wiring: --run identifies every user form ----------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "root")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_recheck_to_one_pass(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_RECURSIVE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library tree_eval_bottom_up"
    namespace = namespace_of(out.read_text())
    assert namespace["root"]([1, 1, 0, 1], [AND, XOR, XOR]) == 0
    assert namespace["root"]([2], []) == 2


# -- growth: re-checking children is quadratic in the leaves, one pass linear ---
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("tree_eval_recheck"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("tree_eval_bottom_up"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
