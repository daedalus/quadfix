"""Tests for the tchoukaillon problem: OEIS A382454, Mahonian M(2n+1, n)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "tchoukaillon"

# The OEIS Python code verbatim, plus the prefix-sum rewrite, plus two surface
# forms identify() must recognize (a renamed version of the loop, and the
# bitshift-free variant `2 * n + 2` instead of `(n << 1) + 2`).
SOURCE_LOOP = (
    "def a(n):\n"
    "    if n == 0:\n"
    "        return 1\n"
    "    p = [1]\n"
    "    for j in range(1, (n << 1) + 2):\n"
    "        np = [0] * (len(p) + j - 1)\n"
    "        for k in range(len(p)):\n"
    "            for l in range(j):\n"
    "                if (kl := k + l) <= n:\n"
    "                    np[kl] += p[k]\n"
    "        p = np[:n + 1]\n"
    "    return p[n]\n"
)
SOURCE_PREFIX = (
    "def a(n):\n"
    "    if n == 0:\n"
    "        return 1\n"
    "    p = [1]\n"
    "    for j in range(1, (n << 1) + 2):\n"
    "        m = min(len(p) + j - 1, n + 1)\n"
    "        pre = [0]\n"
    "        for x in p:\n"
    "            pre.append(pre[-1] + x)\n"
    "        L = len(p)\n"
    "        p = [pre[min(i, L - 1) + 1] - pre[max(0, i - j + 1)]\n"
    "             for i in range(m)]\n"
    "    return p[n]\n"
)
# Bitshift-free surface form of the loop: equivalent, and the only form a Z3
# proof can walk past the (now-supported) lshift.
SOURCE_LOOP_NO_BITSHIFT = SOURCE_LOOP.replace("(n << 1) + 2", "2 * n + 2")
SURFACE = {
    "loop": SOURCE_LOOP,
    "prefix": SOURCE_PREFIX,
    "loop_no_bitshift": SOURCE_LOOP_NO_BITSHIFT,
}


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
        input_gen="lambda n, rng: [(n,)]",
        # the slow impl traces ~n^2.8 lines; sizes are kept small so the
        # identify() budget (opts.budget // 10) and the measure_target budget
        # (opts.budget) both cover the worst case at the largest size.
        sizes=[8, 12, 16],
        time_sizes=[20, 30, 40],
        budget=10_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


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


# -- oracle by hand, from the OEIS A382454 sequence (Rule 27) ---------------
@pytest.mark.parametrize(
    "n, expected",
    [
        (0, 1),
        (1, 2),
        (2, 9),
        (3, 49),
        (4, 285),
        (5, 1717),
        (6, 10569),
        (7, 66013),
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_tchoukaillon(n) == expected


# -- edge cases (Rule 29): 0 and 1, bools, negative rejected by the oracle ---
@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 5, True, False])
def test_edge_cases_match_oeis(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", acl.oracle_tchoukaillon(int(n))), (name, n)


def test_oracle_raises_on_negative():
    # Oracle rejects n < 0; the library impls return whatever Python's range
    # and indexing do (typically 1 for n = -1, IndexError for n < -1).
    with pytest.raises(ValueError):
        acl.oracle_tchoukaillon(-1)


# -- recurrence: a(n) == M(2n+1, n); spot-check via the Mahonian identity -----
def test_matches_mahonian_via_independent_count():
    # Independently count permutations of {1..2n+1} with exactly n inversions,
    # by brute enumeration, for small n. This is Rule 27: derive one side
    # independently of the oracle and the library impls.
    import itertools

    def mahonian_brute(N, K):
        count = 0
        for perm in itertools.permutations(range(1, N + 1)):
            inv = sum(1 for i in range(N) for j in range(i + 1, N) if perm[i] > perm[j])
            if inv == K:
                count += 1
        return count

    for n in range(0, 5):  # 9! is already 362880; keep it small
        assert acl.oracle_tchoukaillon(n) == mahonian_brute(2 * n + 1, n), n
        for name in impls(False):
            assert lib(name)(n) == mahonian_brute(2 * n + 1, n), (name, n)


# -- falsification: the decoy is caught at its minimal counterexample --------
def test_decoy_fails_on_its_counterexample():
    # pre[min(i, L-1)] instead of pre[min(i, L-1) + 1]: at n = 1, j = 1, i = 0
    # this reads pre[0] = 0 instead of pre[1] = p[0] = 1, so a(1) is 0, not 2.
    assert lib("tchoukaillon_off_by_one_decoy")(1) != acl.oracle_tchoukaillon(1)
    assert lib("tchoukaillon_off_by_one_decoy")(1) == 0


# -- wiring: --run identifies every user form -------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


# -- wiring: --rewrite replaces the loop with the prefix-sum version --------
def test_run_rewrites_the_loop_to_the_prefix_sum(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_LOOP, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"].startswith("library tchoukaillon_prefix")
    namespace = namespace_of(out.read_text())
    # Re-verify the rewritten file against the OEIS values.
    assert namespace["a"](0) == 1
    assert namespace["a"](1) == 2
    assert namespace["a"](5) == 1717
    assert namespace["a"](7) == 66013


# -- growth: the prefix-sum version is faster than the loop on large input ---
def test_prefix_is_faster_than_the_loop_on_a_large_input():
    slow, fast = lib("tchoukaillon_loop"), lib("tchoukaillon_prefix")
    best_slow = best_fast = float("inf")
    for _ in range(3):
        t0 = time.perf_counter()
        expected = slow(40)
        best_slow = min(best_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        got = fast(40)
        best_fast = min(best_fast, time.perf_counter() - t0)
    assert got == expected
    assert best_fast < best_slow
