"""Tests for squarefree_count: how many k in 1..n are squarefree (Euler 193)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "squarefree_count"
SURFACE = {
    "is_squarefree": (
        "def count_sqf(n):\n"
        "    total = 0\n"
        "    for k in range(1, n + 1):\n"
        "        if all(k % (d * d) != 0 for d in range(2, int(k ** 0.5) + 1)):\n"
        "            total += 1\n"
        "    return total\n"
    ),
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
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=3_000_000,
    )
    base.update(kw)
    return argparse.Namespace(**base)


def reference(n):
    # independent of the oracle and of the library (Rule 27): strike every multiple of a square
    struck = set()
    for d in range(2, n + 1):
        struck.update(range(d * d, n + 1, d * d))
    return max(n, 0) - len(struck)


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
    "n, expected", [(-1, 0), (0, 0), (1, 1), (3, 3), (4, 3), (10, 7), (100, 61)]
)
def test_oracle_values_by_hand(n, expected):
    # 1..10 without 4, 8, 9
    assert acl.oracle_squarefree_count(n) == expected


def test_oracle_matches_the_independent_reference():
    for n in range(0, 600):
        assert acl.oracle_squarefree_count(n) == reference(n), n


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-3, -1, 0, 1, 2, 3, 4, 8, 9, 99])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 5.0, None])
def test_out_of_domain_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("squarefree_count_trial"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 1 is squarefree and k <= n includes it
    assert lib("squarefree_count_below_decoy")(1) == 0
    assert reference(1) == 1


# -- adversarial -------------------------------------------------------------


def test_adversarial_large_and_around_squares():
    fast = lib("squarefree_count_mobius")
    assert fast(10**6) == 607926  # A071172: squarefree numbers <= 10^6
    for root in (2, 3, 11, 30):
        for n in (root * root - 1, root * root, root * root + 1):
            assert fast(n) == reference(n), n


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "squarefree_count_trial")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library squarefree_count_mobius"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(0,), (1,), (100,)]:
        assert namespace["squarefree_count_trial"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("squarefree_count_trial"), lib("squarefree_count_mobius")
    t0 = time.perf_counter()
    expected = slow(*(20000,))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(20000,))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
