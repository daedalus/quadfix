"""Tests for principal_variation_search implementations under the alpha_beta spec.

PVS is a fail-hard alpha-beta variant: the principal variation child gets a
full window, other children get null windows, and any child that beats the
null window is re-searched with the full window. Shares the alpha_beta oracle
(clamped minimax value) and spec.

See: https://en.wikipedia.org/wiki/Principal_variation_search
"""

from __future__ import annotations

import argparse
import random

import pytest

import quadfix.acl as acl
from quadfix.growth import line_cost

SPEC = "alpha_beta"
SOURCE = (
    "def pvs_value(t, alpha, beta):\n"
    "    def rec(node, is_max, a, b):\n"
    "        if isinstance(node, int):\n"
    "            return node\n"
    "        if is_max:\n"
    "            first = True\n"
    "            for child in node:\n"
    "                if first:\n"
    "                    v = rec(child, False, a, b)\n"
    "                    first = False\n"
    "                else:\n"
    "                    v = rec(child, False, a, a + 1)\n"
    "                    if a < v < b:\n"
    "                        v = rec(child, False, a, b)\n"
    "                a = max(a, v)\n"
    "                if a >= b:\n"
    "                    return b\n"
    "            return a\n"
    "        first = True\n"
    "        for child in node:\n"
    "            if first:\n"
    "                v = rec(child, True, a, b)\n"
    "                first = False\n"
    "            else:\n"
    "                v = rec(child, True, b - 1, b)\n"
    "                if a < v < b:\n"
    "                    v = rec(child, True, a, b)\n"
    "            b = min(b, v)\n"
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


def pvs_impls(decoy):
    return [
        n
        for n, s, d, _src in acl.LIBRARY_SOURCES
        if s == SPEC and d == decoy and n.startswith("pvs_")
    ]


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
    assert pvs_impls(False) and pvs_impls(True)
    for name in pvs_impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in pvs_impls(True):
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
    for name in pvs_impls(False):
        assert acl.run_safe(lib(name), (t, alpha, beta)) == ("ok", expected), (name, t)


def test_float_leaf_raises_like_oracle():
    for fn in [acl.oracle_alpha_beta] + [lib(n) for n in pvs_impls(False)]:
        with pytest.raises(TypeError):
            fn(1.5, 0, 3)


# -- falsification: no-research decoy fails on [0,[5]] w(0,10) ---------------
def test_decoys_fail_on_their_counterexamples():
    # PVS without re-search: null-window [0,1] on [5] gives 1, never re-search
    # with full window, so returns 1 instead of 5.
    assert lib("pvs_no_research_decoy")([0, [5]], 0, 10) != acl.oracle_alpha_beta([0, [5]], 0, 10)


# -- adversarial: best child last under tight windows ------------------------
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
            for name in pvs_impls(False):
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
    assert namespace["pvs_value"]([5, [1, 2], 3], 0, 3) == 3


def test_replacement_is_faster_on_a_long_input():
    # PVS with ordering vs plain alpha-beta on the spec worst case:
    # ascending leaves, best child last — plain visits nearly every node,
    # PVS + first-child ordering cuts off early via null windows.
    args = acl.SPECS[SPEC].worst(4096, random.Random(7))[0]
    slow, fast = lib("alphabeta_plain"), lib("pvs_search")
    expected = slow(*args)
    assert fast(*args) == expected
    assert line_cost(fast, args) < line_cost(slow, args)


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("pvs_search"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"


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
