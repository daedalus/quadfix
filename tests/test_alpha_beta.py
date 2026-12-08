"""Tests for the alpha_beta problem: fail-hard alpha-beta over a game tree
with window [alpha, beta]; the result is the game-tree value clamped to the
window (the root maximises, levels alternate, leaves hold scores)."""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import line_cost

SPEC = "alpha_beta"
SOURCE = (
    "def ab_value(t, alpha, beta):\n"
    "    def rec(node, is_max, a, b):\n"
    "        if isinstance(node, int):\n"
    "            return node\n"
    "        if is_max:\n"
    "            for child in node:\n"
    "                a = max(a, rec(child, False, a, b))\n"
    "                if a >= b:\n"
    "                    return b\n"
    "            return a\n"
    "        for child in node:\n"
    "            b = min(b, rec(child, True, a, b))\n"
    "            if b <= a:\n"
    "                return a\n"
    "        return b\n"
    "    return max(alpha, min(beta, rec(t, True, alpha, beta)))\n"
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


def balanced(leaves, best_first=False):
    values = iter(((i * 7) % 5) - 2 for i in range(leaves))

    def rec(count, is_max):
        if count == 1:
            return next(values)
        left = count // 2
        a = rec(left, not is_max)
        b = rec(count - left, not is_max)
        av = acl.oracle_minimax(a, not is_max)
        bv = acl.oracle_minimax(b, not is_max)
        kids = ([a, b] if av >= bv else [b, a]) if is_max else [a, b] if av <= bv else [b, a]
        return kids if best_first else kids[::-1]

    return rec(leaves, True)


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
    assert acl.oracle_alpha_beta([[1, 9], [2, 3]], 0, 10) == 2  # value 2, inside window
    assert acl.oracle_alpha_beta([5, [1, 2], 3], 0, 3) == 3  # value 5, clamped to beta
    assert acl.oracle_alpha_beta([5, [1, 2], 3], -10, 10) == 5  # value 5, inside window
    assert acl.oracle_alpha_beta(-1, 0, 0) == 0  # leaf below the window
    assert acl.oracle_alpha_beta(7, 0, 3) == 3
    assert acl.oracle_alpha_beta(7, 10, 20) == 10  # leaf above the window
    assert acl.oracle_alpha_beta([[-1, 0]], -5, 5) == -1


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "t,alpha,beta",
    [
        (0, 0, 0),
        (-1, 0, 0),
        (7, 0, 3),
        (7, 10, 20),
        ([7], 3, 3),
        ([True, 0], 0, 5),
        ([[-1, 0]], -5, 5),
        ([[1, 9], [2, 3]], 0, 10),
        ([5, [1, 2], 3], 0, 3),
        ([5, [1, 2], 3], 2, 4),
    ],
)
def test_edge_cases_match_oracle(t, alpha, beta):
    expected = acl.oracle_alpha_beta(t, alpha, beta)
    for name in impls(False):
        assert acl.run_safe(lib(name), (t, alpha, beta)) == ("ok", expected), (name, t)


def test_float_leaf_raises_like_oracle():
    for fn in [acl.oracle_alpha_beta] + [lib(n) for n in impls(False)]:
        with pytest.raises(TypeError):
            fn(1.5, 0, 3)


# -- falsification: the decoy is kept for a minimal counterexample -----------
def test_decoys_fail_on_their_counterexamples():
    # fail-soft returns escape the window: a leaf below alpha stays below
    assert lib("alphabeta_badbound_decoy")(-1, 0, 0) != acl.oracle_alpha_beta(-1, 0, 0)
    # ... and a value above beta is returned unclamped
    t = [5, [1, 2], 3]
    assert lib("alphabeta_badbound_decoy")(t, 0, 3) != acl.oracle_alpha_beta(t, 0, 3)


# -- adversarial: best child last (plain suffers) under tight windows --------
@pytest.mark.parametrize("n", [2, 3, 10, 65])
def test_adversarial_shapes(n):
    chain = 3
    for _ in range(n):
        chain = [chain]
    cases = [chain, balanced(2 * n), balanced(2 * n + 1, best_first=True), [[0, n]] * n]
    windows = [(0, 0), (-1, 2), (0, 3), (-10, 10)]
    for t in cases:
        for alpha, beta in windows:
            expected = acl.oracle_alpha_beta(t, alpha, beta)
            for name in impls(False):
                assert lib(name)(t, alpha, beta) == expected, (name, n, alpha, beta)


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
    assert namespace["ab_value"]([5, [1, 2], 3], 0, 3) == 3


def test_replacement_is_faster_on_a_long_input():
    # the spec worst case: ascending leaves, best child last — plain alpha-beta
    # visits nearly every node, ordering by first leaf prunes; line cost is the
    # deterministic version of the same claim
    args = acl.SPECS[SPEC].worst(4096, random.Random(7))[0]
    slow, fast = lib("alphabeta_plain"), lib("alphabeta_ordered")
    expected = slow(*args)
    assert fast(*args) == expected
    assert line_cost(fast, args) < line_cost(slow, args)


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("alphabeta_ordered"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
