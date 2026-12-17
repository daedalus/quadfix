"""Tests for min_jumps: the greedy level scan instead of a quadratic DP."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "min_jumps"
SURFACE = (
    "def jumps(a):\n"
    "    n = len(a)\n"
    "    if n <= 1:\n"
    "        return 0\n"
    "    best = [None] * n\n"
    "    best[0] = 0\n"
    "    for i in range(1, n):\n"
    "        for j in range(i):\n"
    "            if best[j] is not None and j + a[j] >= i:\n"
    "                if best[i] is None or best[j] + 1 < best[i]:\n"
    "                    best[i] = best[j] + 1\n"
    "    return -1 if best[n - 1] is None else best[n - 1]\n"
)


def reference(a):
    """BFS over positions, independent of the oracle (Rule 27)."""
    n = len(a)
    dist = [-1] * n
    if n:
        dist[0] = 0
    queue = [0] if n else []
    for i in queue:
        for j in range(i + 1, min(n, i + a[i] + 1)):
            if dist[j] < 0:
                dist[j] = dist[i] + 1
                queue.append(j)
    return dist[n - 1] if n else 0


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
    ([], 0),
    ([0], 0),  # already there
    ([1], 0),
    ([1, 1], 1),
    ([2, 0, 0], 1),
    ([1, 0, 0], -1),  # stuck at index 1
    ([2, 3, 0, 0], 2),  # the farthest jump wins: 0 -> 1 -> 3
    ([1, 1, 1], 2),
]


@pytest.mark.parametrize("a, want", HAND)
def test_values_by_hand(a, want):
    assert acl.SPECS[SPEC].oracle(a) == want
    assert reference(a) == want
    assert lib("jumps_greedy")(a) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # always jumps the maximum: 0 -> 2, and a[2] = 0 is a dead end
    assert lib("jumps_blind_decoy")([2, 3, 0, 0]) == -1
    assert reference([2, 3, 0, 0]) == 2
    # the last index is counted as a level of its own
    assert lib("jumps_off_by_one_decoy")([1, 1]) == 2
    assert reference([1, 1]) == 1


# -- adversarial: all ones, one big jump, unreachable tail, long input --------
@pytest.mark.parametrize(
    "a",
    [
        [1] * 100,
        [100] + [0] * 100,
        [0] * 5,
        [2] * 50,
        [i % 4 for i in range(100)],
    ],
)
def test_adversarial_inputs(a):
    assert lib("jumps_greedy")(a) == reference(a)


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
    assert dyn["replacement"]["origin"] == "library jumps_greedy"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["jumps"]([2, 3, 0, 0]) == 2
