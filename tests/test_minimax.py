"""Tests for the minimax problem: the value of a game tree under optimal play
(the root maximises, levels alternate min/max, leaves hold scores)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "minimax"
SOURCE = (
    "def game_value(t):\n"
    "    def rec(node, is_max):\n"
    "        if isinstance(node, int):\n"
    "            return node\n"
    "        values = [rec(child, not is_max) for child in node]\n"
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
    assert acl.oracle_minimax([[1, 9], [2, 3]]) == 2  # max(min(1,9), min(2,3))
    assert acl.oracle_minimax([5, [1, 2], 3]) == 5  # max(5, min(1,2), 3)
    assert acl.oracle_minimax([[-1, 0]]) == -1  # the only child is a min node
    assert acl.oracle_minimax([-1, 0]) == 0  # root max over leaves
    assert acl.oracle_minimax(7) == 7
    assert acl.oracle_minimax([7]) == 7
    assert acl.oracle_minimax([[7]]) == 7
    assert acl.oracle_minimax([[1, 9], [2, 3], [0, 100]]) == 2


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "t",
    [
        0,
        -3,
        [7],
        [[7]],
        [-1, 0],
        [[-1, 0]],
        [True, 0],
        [1, 1, 1],
        [[1, 9], [2, 3]],
        [5, [1, 2], 3],
        [[[[9]]]],
        [[0, 100], [2, 3], [1, 9]],
    ],
)
def test_edge_cases_match_oracle(t):
    expected = acl.oracle_minimax(t)
    for name in impls(False):
        assert acl.run_safe(lib(name), (t,)) == ("ok", expected), (name, t)


def test_float_leaf_raises_like_oracle():
    t = [1, 1.5]
    for fn in [acl.oracle_minimax] + [lib(n) for n in impls(False)]:
        with pytest.raises(TypeError):
            fn(t)


# -- falsification: the decoys are kept for minimal counterexamples ----------
def test_decoys_fail_on_their_counterexamples():
    # every node treated as max: the min node under the root is not minimised
    assert lib("minimax_alwaysmax_decoy")([[-1, 0]]) != acl.oracle_minimax([[-1, 0]])
    # pruning on the first improvement instead of on a cutoff: later leaves matter
    assert lib("minimax_badprune_decoy")([-1, 0]) != acl.oracle_minimax([-1, 0])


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
        [[0, n]] * n,
        [n] + [[-n, n]] * n,
    ]
    for t in cases:
        expected = acl.oracle_minimax(t)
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
    assert namespace["game_value"]([[1, 9], [2, 3]]) == 2


def test_replacement_is_faster_on_a_long_input():
    args = (balanced(4096),)
    slow, fast = lib("minimax_plain"), lib("minimax_pruned")
    t0 = time.perf_counter()
    expected = slow(*args)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*args)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow


def test_fast_growth_is_linear():
    g = acl.measure_growth(lib("minimax_pruned"), acl.SPECS[SPEC], [50, 100, 200, 400])
    assert g.label == "~n"
