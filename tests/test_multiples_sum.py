"""Tests for the multiples_sum problem: sum of the k in [0, n) divisible by 3 or 5."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "multiples_sum"
SURFACE = {
    "generator": "def p1(n):\n    return sum(k for k in range(n) if k % 3 == 0 or k % 5 == 0)\n",
    "loop": (
        "def p1(n):\n    total = 0\n    for k in range(1, n):\n"
        "        if k % 3 == 0 or k % 5 == 0:\n            total += k\n    return total\n"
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
    # independent of the oracle and of the library (Rule 27): every multiple listed
    return sum(set(range(0, max(n, 0), 3)) | set(range(0, max(n, 0), 5)))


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
@pytest.mark.parametrize("n, expected", [(10, 23), (16, 60), (1000, 233168), (0, 0), (1, 0)])
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_multiples_sum(n) == expected


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize("n", [-5, -1, 0, 1, 3, 4, 5, 6, 15, 16])
def test_edge_cases_match_the_reference(n):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", reference(n)), (name, n)


@pytest.mark.parametrize("n", [True, False, 3.0, None])
def test_non_int_keeps_the_reference_form(n):
    slow = acl.run_safe(lib("multiples_sum_scan"), (n,))
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == slow, (name, n)


# -- falsification: each decoy is kept for a minimal counterexample ----------
def test_decoy_fails_on_its_counterexample():
    # 15 counted twice: 3 + 5 + 6 + 9 + 10 + 12 + 15 + 15 = 75
    assert lib("multiples_sum_no_overlap_decoy")(16) == 75
    assert reference(16) == 60
    assert all(lib("multiples_sum_no_overlap_decoy")(n) == reference(n) for n in range(16))


# -- adversarial: every residue class around the lcm 15 ----------------------
def test_adversarial_every_residue_mod_15():
    for n in range(0, 15 * 8 + 1):
        assert lib("multiples_sum_closed")(n) == reference(n), n


# -- wiring: --run identifies every user form and rewrites it ----------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SURFACE["generator"], opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library multiples_sum_closed"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for n in (0, 10, 16, 1000):
        assert namespace["p1"](n) == reference(n), n


# -- growth: the closed form is faster on a large input ----------------------
def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("multiples_sum_scan"), lib("multiples_sum_closed")
    t0 = time.perf_counter()
    expected = slow(100_000)
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(100_000)
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
