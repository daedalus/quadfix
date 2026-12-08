"""Tests for the power_swap problems: pairs whose powers swap, x ** y == y ** x (mod n).

power_swap_pairs counts 1 <= x < y <= n; power_swap_ordered counts every ordered
pair 1 <= x, y <= n, the diagonal included.
"""

from __future__ import annotations

import argparse
import time
import tracemalloc

import pytest

import quadfix.acl as acl

PAIRS = "power_swap_pairs"
ORDERED = "power_swap_ordered"
FAST = {PAIRS: "power_swap_pairs_rolling", ORDERED: "power_swap_ordered_rolling"}
ORACLE = {PAIRS: acl.oracle_power_swap_pairs, ORDERED: acl.oracle_power_swap_ordered}
SPECS = [PAIRS, ORDERED]

# The two double loops the library replaces, kept here as the surface forms identify() must recognize.
SCAN_PAIRS = (
    "def f(n):\n"
    "    S = 0\n"
    "    for x in range(1, n + 1):\n"
    "        for y in range(x + 1, n + 1):\n"
    "            if pow(x, y, n) == pow(y, x, n):\n"
    "                S += 1\n"
    "    return S\n"
)
SCAN_ORDERED = SCAN_PAIRS.replace("range(x + 1, n + 1)", "range(1, n + 1)")
SCANS = {PAIRS: SCAN_PAIRS, ORDERED: SCAN_ORDERED}

# n at which the rolling form takes over from the double loop (see the library comment)
CUTOFF = 32


def lib(name):
    src = next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)
    return acl.load(src, f"test:{name}")


def scan(spec):
    return acl.load(SCANS[spec], f"test:scan:{spec}")


def impls(spec, decoy):
    return [n for n, s, d, _src in acl.LIBRARY_SOURCES if s == spec and d == decoy]


def opts(**kw):
    base = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


# -- control first: the oracle against itself must pass (Rule 19) -----------
@pytest.mark.parametrize("spec", SPECS)
def test_oracle_passes_its_own_spec(spec):
    cex, checked = acl.SPECS[spec].verify(acl.SPECS[spec].oracle)
    assert cex is None and checked >= 1


@pytest.mark.parametrize("spec", SPECS)
def test_library_passes_and_decoys_fail(spec):
    assert impls(spec, False) and impls(spec, True)
    for name in impls(spec, False):
        assert acl.SPECS[spec].verify(lib(name))[0] is None, name
    for name in impls(spec, True):
        assert acl.SPECS[spec].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) ---------------------------
# n = 4: of the six pairs only (2, 4) swaps (2 ** 4 and 4 ** 2 are both 0 mod 4), so 1 pair,
# and 4 diagonal + 2 ordered copies = 6. n = 10, 50, 100 were counted with three-argument pow.
HAND = [
    (0, 0, 0),
    (1, 0, 1),
    (2, 0, 2),
    (3, 0, 3),
    (4, 1, 6),
    (10, 3, 16),
    (50, 41, 132),
    (100, 145, 390),
    (-5, 0, 0),
]


@pytest.mark.parametrize("n, pairs, ordered", HAND)
def test_oracle_values_by_hand(n, pairs, ordered):
    assert acl.oracle_power_swap_pairs(n) == pairs
    assert acl.oracle_power_swap_ordered(n) == ordered


# -- the diagonal always swaps, each other pair counts twice (independent of the oracle) -------
@pytest.mark.parametrize("n", [0, 1, 7, 33, 64, 97])
def test_ordered_is_diagonal_plus_twice_the_pairs(n):
    expected = max(n, 0) + 2 * acl.oracle_power_swap_pairs(n)
    assert lib(FAST[ORDERED])(n) == expected == acl.oracle_power_swap_ordered(n)


# -- edge cases (Rule 29): empty range, one element, negatives, bools --------
@pytest.mark.parametrize("spec", SPECS)
@pytest.mark.parametrize("n", [-3, 0, 1, 2, 3, True, False])
def test_edge_cases_match_oracle(spec, n):
    expected = ORACLE[spec](int(n))
    for name in impls(spec, False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------
@pytest.mark.parametrize(
    "name, n",
    [
        # the exponent lags one step: 1 ** 2 == 2 ** 1 mod 2 is wrongly reported for n = 2
        ("power_swap_pairs_stale_decoy", 2),
        # x == y counted: n = 1 gives 1, not 0
        ("power_swap_pairs_diagonal_decoy", 1),
        # the diagonal forgotten: n = 1 gives 0, not 1
        ("power_swap_ordered_no_diagonal_decoy", 1),
        # unordered pairs counted once: n = 4 gives 5, not 6
        ("power_swap_ordered_once_decoy", 4),
    ],
)
def test_decoys_fail_on_their_counterexample(name, n):
    spec = next(s for nm, s, _d, _src in acl.LIBRARY_SOURCES if nm == name)
    assert lib(name)(n) != ORACLE[spec](n), name


# -- adversarial: both sides of the cutoff, primes, powers of two, squares, n = 2p ------------
@pytest.mark.parametrize("spec", SPECS)
@pytest.mark.parametrize("n", [CUTOFF - 1, CUTOFF, CUTOFF + 1, 37, 49, 64, 74, 97, 121, 128])
def test_adversarial_sizes(spec, n):
    expected = ORACLE[spec](n)
    for name in impls(spec, False):
        assert lib(name)(n) == expected, (name, n)


@pytest.mark.parametrize("spec", SPECS)
def test_rolling_branch_matches_the_scan_on_larger_n(spec):
    # n > the oracle's comfortable range: the scan with three-argument pow is the reference
    for n in (255, 256, 257, 300):
        assert lib(FAST[spec])(n) == scan(spec)(n), n


# -- fallback: inputs the rolling path does not take must behave like the scan ----------
class IntLike(int):
    def __add__(self, other):  # a subclass may redefine arithmetic
        return int.__add__(self, other) - 1


@pytest.mark.parametrize("spec", SPECS)
@pytest.mark.parametrize("arg", [40.0, "40", None, IntLike(40), IntLike(5)])
def test_inexact_inputs_behave_like_the_scan(spec, arg):
    got = acl.run_safe(lib(FAST[spec]), (arg,))
    want = acl.run_safe(scan(spec), (arg,))
    assert repr(got) == repr(want), (arg, got, want)


# -- wiring: --run identifies it and measures it; the rewrite follows the measured gain ------
@pytest.mark.parametrize("spec", SPECS)
def test_identified_and_rewrite_follows_the_measured_gain(tmp_path, spec):
    # both sides are n^2 steps, ~3-4x apart: whether the measured slopes differ by enough to
    # rewrite depends on timing noise, so assert that exactly one of the two outcomes happened
    # and that a written rewrite is correct
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SCANS[spec], opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == spec
    assert dyn["replacement"]["origin"] == f"library {FAST[spec]}"
    assert ("rewrite_skipped" in dyn) != out.exists()
    if not out.exists():
        return
    namespace = {}
    exec(compile(out.read_text(), str(out), "exec"), namespace)  # noqa: S102
    for n in (10, 40, 100):
        assert namespace["f"](n) == ORACLE[spec](n), n


# -- the speedup is real and memory stays linear -----------------------------
@pytest.mark.parametrize("spec", SPECS)
def test_replacement_is_faster_on_a_large_input(spec):
    n = 600
    assert lib(FAST[spec])(n) == scan(spec)(n)
    t_slow = t_fast = float("inf")
    for _ in range(3):  # interleaved min-of-N: a loss within noise is not slower
        t0 = time.perf_counter()
        scan(spec)(n)
        t_slow = min(t_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        lib(FAST[spec])(n)
        t_fast = min(t_fast, time.perf_counter() - t0)
    assert t_fast < t_slow


@pytest.mark.parametrize("spec", SPECS)
def test_memory_is_linear_in_n(spec):
    # an n x n table of powers would need 4 n^2 bytes (4 MB at n = 1000): the rolling form keeps lists of n
    fn = lib(FAST[spec])
    tracemalloc.start()
    try:
        fn(1000)
        _current, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    assert peak < 500_000, peak
