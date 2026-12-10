"""Tests for block_fill_count: rows of n cells filled with blocks of length >= 3, gaps between."""

from __future__ import annotations

import argparse
import itertools
import time

import pytest

import quadfix.acl as acl

SPEC = "block_fill_count"
SOURCE = (
    "def compute(n):\n"
    "    ways = [1, 1, 1]\n"
    "    for i in range(3, n + 1):\n"
    "        ways.append(ways[i - 1] + 1 + sum(ways[: i - 3]))\n"
    "    return ways[n]\n"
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


def reference(n):
    # independent of the oracle and of the library (Rule 27): every 0/1 row, each run of 1s >= 3
    return sum(
        all(len(list(run)) >= 3 for bit, run in itertools.groupby(row) if bit)
        for row in itertools.product((0, 1), repeat=n)
    )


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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "n, expected", [(0, 1), (1, 1), (2, 1), (3, 2), (4, 4), (7, 17), (50, 16475640049)]
)
def test_oracle_values_by_hand(n, expected):
    # Euler 114: a row of seven has 17 fillings, a row of fifty 16475640049
    assert acl.oracle_block_fill_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 16):
        assert acl.oracle_block_fill_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 5, 6, 12])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [-1, -4, True, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("block_fill_count_slices"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


def test_wide_value_is_exact():
    # the recurrence f(n) = 2 f(n-1) - f(n-2) + f(n-4) follows from the prefix sum
    fast = lib("block_fill_count_running")
    f = [fast(n) for n in range(0, 300)]
    assert all(f[n] == 2 * f[n - 1] - f[n - 2] + f[n - 4] for n in range(5, 300))


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # the prefix one index too long: a row of 3 also counts f(0) for a block that does not fit
    assert lib("block_fill_count_long_prefix_decoy")(3) == 3
    assert reference(3) == 2


# -- adversarial: rows just at and past the minimum block ---------------------
def test_adversarial_lengths_around_the_block_minimum():
    fast = lib("block_fill_count_running")
    for n in range(0, 15):
        assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
def test_run_identifies_and_rewrites(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library block_fill_count_running"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (0, 3, 7, 12):
        assert namespace["compute"](n) == reference(n), n


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("block_fill_count_slices"), lib("block_fill_count_running")
    t0 = time.perf_counter()
    expected = slow(3000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(3000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
