"""Tests for spiral_diagonal_sum: the ring formula instead of the whole matrix."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl

SPEC = "spiral_diagonal_sum"
SURFACE = (
    "def diag_sum(n):\n"
    "    if n <= 0:\n"
    "        return 0\n"
    "    grid = [[0] * n for _ in range(n)]\n"
    "    x = y = 0\n"
    "    dx, dy = 1, 0\n"
    "    for value in range(n * n, 0, -1):\n"
    "        grid[x][y] = value\n"
    "        nx, ny = x + dx, y + dy\n"
    "        if 0 <= nx < n and 0 <= ny < n and grid[nx][ny] == 0:\n"
    "            x, y = nx, ny\n"
    "        else:\n"
    "            dx, dy = -dy, dx\n"
    "            x, y = x + dx, y + dy\n"
    "    total = 0\n"
    "    for i in range(n):\n"
    "        total += grid[i][i] + grid[i][n - 1 - i]\n"
    "    if n % 2 == 1:\n"
    "        total -= grid[n // 2][n // 2]\n"
    "    return total\n"
)


def reference(n):
    """Walk the spiral with a visited set of coordinates, then sum the diagonals.

    Independent of both the oracle (which reads a matrix) and the formula (Rule 27).
    """
    if n <= 0:
        return 0
    seen = {}
    x = y = 0
    dx, dy = 1, 0
    for value in range(n * n, 0, -1):
        seen[(x, y)] = value
        nx, ny = x + dx, y + dy
        if 0 <= nx < n and 0 <= ny < n and (nx, ny) not in seen:
            x, y = nx, ny
        else:
            dx, dy = -dy, dx
            x, y = x + dx, y + dy
    total = 0
    for i in range(n):
        total += seen[(i, i)] + seen[(i, n - 1 - i)]
    if n % 2:
        total -= seen[(n // 2, n // 2)]
    return total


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
    (0, 0),
    (1, 1),
    (2, 10),  # 4 1 / 3 2: 4 + 2 + 1 + 3
    (3, 25),  # 9 2 3 / 8 1 4 / 7 6 5: 9 + 1 + 5 + 3 + 7, centre once
    (4, 56),  # 16 + 4 + 2 + 10 and 7 + 1 + 3 + 13
    (5, 101),
    (-3, 0),
]


@pytest.mark.parametrize("n, want", HAND)
def test_values_by_hand(n, want):
    assert acl.SPECS[SPEC].oracle(n) == want
    assert reference(n) == want
    assert lib("spiral_ring_sum")(n) == want


# -- falsification: minimal counterexamples ----------------------------------
def test_decoy_fails_on_its_counterexample():
    # the ring sum without its + 6: the side-2 ring is 4 short
    assert lib("spiral_ring_short_decoy")(2) == 4
    assert reference(2) == 10
    # the centre removed even when the two diagonals do not share one
    assert lib("spiral_center_decoy")(2) == 9
    assert reference(2) == 10


# -- adversarial: both parities, long input ----------------------------------
@pytest.mark.parametrize("n", [6, 7, 50, 51, 200, 201, 999, 1000])
def test_adversarial_inputs(n):
    assert lib("spiral_ring_sum")(n) == reference(n)


def test_identified_and_rewritten(tmp_path):
    out = tmp_path / "fast.py"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[20, 40, 80],
        time_sizes=[100, 200, 400],
        budget=3_000_000,
    )
    report = acl.analyze_program("t.py", SURFACE, opts)
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library spiral_ring_sum"
    ns = {}
    exec(out.read_text(), ns)
    assert ns["diag_sum"](5) == 101
