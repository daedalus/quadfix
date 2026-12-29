"""Tests for the expectiminimax problem: the value of a game tree with chance
nodes under optimal play (the root maximises, adversarial levels alternate,
chance nodes take the weighted average of their children by integer weights,
leaves hold scores in [-3, 3]).

Tree encoding: int = leaf, list = max/min node (alternating, root max),
tuple of (weight, child) pairs = chance node. Chance nodes pass the
max/min parity through unchanged, so max -> chance -> min alternates.
"""

from __future__ import annotations

import argparse
import random
from fractions import Fraction

import pytest

import quadfix.acl as acl
from quadfix.growth import line_cost

SPEC = "expectiminimax"
SOURCE = (
    "def expecti_value(t):\n"
    "    from fractions import Fraction\n"
    "    def rec(node, is_max):\n"
    "        if isinstance(node, int):\n"
    "            return node\n"
    "        if isinstance(node, tuple):\n"
    "            total = sum(w for w, _c in node)\n"
    "            return sum(Fraction(w) * rec(c, is_max) for w, c in node) / total\n"
    "        values = [rec(c, not is_max) for c in node]\n"
    "        return max(values) if is_max else min(values)\n"
    "    return rec(t, True)\n"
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


def balanced(leaves, best_first=True):
    # balanced binary tree, leaves ((i*7)%5)-2 in [-2, 2]; chance tuples wrap
    # list subtrees in the bottom levels; list children ordered best-first
    # (or reversed) by expectiminimax value
    values = iter(((i * 7) % 5) - 2 for i in range(leaves))
    import math

    depth = max(1, round(math.log2(max(2, leaves))))

    def rec_list(count, is_max, d):
        if count <= 1:
            return next(values)
        left = count // 2
        a = rec_chance(left, not is_max, d + 1)
        b = rec_chance(count - left, not is_max, d + 1)
        av = acl.oracle_expectiminimax(a, not is_max)
        bv = acl.oracle_expectiminimax(b, not is_max)
        kids = ([a, b] if av >= bv else [b, a]) if is_max else [a, b] if av <= bv else [b, a]
        return kids if best_first else kids[::-1]

    def rec_chance(count, is_max, d):
        if count <= 1:
            return next(values)
        if depth - d > 2:
            return rec_list(count, is_max, d)
        if (count + d) % 3 == 0:
            return rec_list(count, is_max, d)
        parts = [count // 2, count - count // 2]
        return tuple((1 + (i % 2), rec_list(p, is_max, d + 1)) for i, p in enumerate(parts))

    return rec_list(leaves, True, 0)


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


# -- oracle by hand, from the definition -------------------------------------
def test_oracle_values_by_hand():
    o = acl.oracle_expectiminimax
    assert o([[1, 2], [0, 3]]) == 1  # max(min(1,2), min(0,3)); no chance: minimax
    assert o([((1, 0), (1, 2))]) == 1  # max over one chance child: avg(0, 2)
    assert o(((1, 0), (1, 2))) == 1  # chance root: avg(0, 2)
    assert o(((2, 0), (1, 3))) == 1  # weighted: (2*0 + 3) / 3
    assert o(((1, -1), (1, 1))) == 0  # avg(-1, 1)
    assert o(((1, 1), (1, 2))) == Fraction(3, 2)
    # max -> chance -> min: max(avg(min(3, 0), min(1, 2))) = avg(0, 1)
    assert o([((1, [3, 0]), (1, [1, 2]))]) == Fraction(1, 2)
    assert o([True, 0]) == 1  # bool leaf counts as 1
    assert o(3) == 3
    assert o([3]) == 3


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "t",
    [
        0,
        -3,
        3,
        [3],
        [[3]],
        [True, 0],
        ((1, 3),),
        ((2, 1), (1, 2)),
        ((1, ((1, 0), (1, 3))),),
        [((1, 0), (1, 2)), -1],
        [((1, [3, 0]), (1, [1, 2]))],
        [[1, 2], [0, 3]],
        [([1, 2],), [0, 3]],
    ],
)
def test_edge_cases_match_oracle(t):
    expected = acl.oracle_expectiminimax(t)
    for name in impls(False):
        assert acl.run_safe(lib(name), (t,)) == ("ok", expected), (name, t)


def test_float_leaf_raises_like_oracle():
    t = [1, 1.5]
    for fn in [acl.oracle_expectiminimax] + [lib(n) for n in impls(False)]:
        with pytest.raises(TypeError):
            fn(t)


# -- falsification: the decoys are kept for minimal counterexamples ----------
def test_decoys_fail_on_their_counterexamples():
    # chance treated as max: avg(0, 2) is 1, the decoy takes 2
    t = [((1, 0), (1, 2))]
    assert lib("expectiminimax_chancemax_decoy")(t) != acl.oracle_expectiminimax(t)
    # unnormalised weights: sum(1*3, 1*3) is 6, the expectation is 3
    t = ((1, 3), (1, 3))
    assert lib("expectiminimax_unnormalized_decoy")(t) != acl.oracle_expectiminimax(t)


def test_regression_leaves_beyond_three(tmp_path):
    # the bounds [-3, 3] of the spec's own leaves were written into the replacement
    t = [4]
    assert acl.oracle_expectiminimax(t) == 4  # control
    assert lib("expectiminimax_fixedbounds_decoy")(t) == 3

    out = tmp_path / "fast.py"
    acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    for t in ([4], [[-50, 9], ((1, 100), (3, 7))], [((1, 10**20), (1, 0)), [5, 8]]):
        assert namespace["expecti_value"](t) == acl.oracle_expectiminimax(t), t


# -- adversarial: deep chains and best-first trees, where pruning bites ------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    chain = 3
    for _ in range(n):
        chain = [chain]
    cases = [
        chain,
        balanced(2 * n),
        balanced(2 * n + 1, best_first=False),
        [[[0, 3]]] * 3,
        [((1, 3), (1, -3))] * 3,
    ]
    for t in cases:
        expected = acl.oracle_expectiminimax(t)
        for name in impls(False):
            assert lib(name)(t) == expected, (name, n)


# -- wiring: --run identifies it, measures it, rewrites it -------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library ")
    assert out.exists()
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    assert namespace["expecti_value"]([((1, 0), (1, 2))]) == 1


def test_replacement_is_faster_on_a_long_input():
    # the spec worst case: balanced best-first tree, chance nodes in the
    # deepest levels — plain *-less evaluation visits every node, bound
    # pruning cuts subtrees whose chance bounds cannot matter
    args = acl.SPECS[SPEC].worst(4096, random.Random(7))[0]
    slow, fast = lib("expectiminimax_plain"), lib("expectiminimax_pruned")
    expected = slow(*args)
    assert fast(*args) == expected
    assert line_cost(fast, args) < line_cost(slow, args)


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("expectiminimax_pruned"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"


def test_regression_pruned_wins_a_noisy_timed_ranking():
    # plain ranks by lines (0.91), pruned by the clock: 0.34 to 0.75, past 0.91 on a loaded
    # CI machine, which then found no faster replacement
    from quadfix.analysis import SLOPE_MARGIN, _pick_ranked

    plain = (0.91, 0, "expectiminimax_plain", "")
    noisy = (0.95, 0, "expectiminimax_pruned", "")
    steep = (0.91 + SLOPE_MARGIN, 0, "expectiminimax_pruned", "")
    assert _pick_ranked([plain, plain]) == plain  # control
    assert _pick_ranked([plain, noisy]) == noisy
    assert _pick_ranked([plain, steep]) == plain  # clearly steeper: no preference
