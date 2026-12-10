"""Tests for max_window_product: the largest product of k consecutive items, items >= 0 (Euler 8, 11)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "max_window_product"
SURFACE = {
    "file_form": (
        "from functools import reduce\n"
        "\n"
        "\n"
        "def f(s, n):\n"
        "    tmp3 = 0\n"
        "    for i in range(0, len(s) - (n - 1)):\n"
        "        tmp1 = [int(x) for x in s[i : i + n]]\n"
        "        tmp2 = reduce((lambda x, y: x * y), tmp1)\n"
        "        if tmp2 > tmp3:\n"
        "            tmp3 = tmp2\n"
        "    return tmp3\n"
    ),
    "index_loops": (
        "def f(a, k):\n"
        "    best = 0\n"
        "    for i in range(len(a) - k + 1):\n"
        "        p = 1\n"
        "        for j in range(i, i + k):\n"
        "            p = p * a[j]\n"
        "        best = max(best, p)\n"
        "    return best\n"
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


def reference(a, k):
    # independent of the oracle and of the library (Rule 27): split at the zeros, then
    # every window inside a zero-free run, product by repeated multiplication
    best, run = 0, []
    for x in a + [0]:
        if x:
            run.append(x)
            continue
        for i in range(len(run) - k + 1):
            p = 1
            for y in run[i : i + k]:
                p *= y
            best = max(best, p)
        run = []
    return best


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
    "a, k, expected",
    [
        ([], 1, 0),
        ([4], 2, 0),
        ([4], 1, 4),
        ([3, 0, 2, 5], 2, 10),
        ([3, 0, 2, 5], 4, 0),
        ([9, 9, 8, 9], 4, 5832),
        ([1, 2, 3], 1, 3),
    ],
)
def test_oracle_values_by_hand(a, k, expected):
    # Euler 8's example: 9 * 9 * 8 * 9 = 5832
    assert acl.oracle_max_window_product(a, k) == expected


def test_oracle_matches_the_independent_reference():
    import random

    rng = random.Random(8)
    for _ in range(300):
        a = [rng.choice((0, 1, 2, 7, 9)) for _ in range(rng.randint(0, 20))]
        k = rng.randint(1, len(a) + 1)
        assert acl.oracle_max_window_product(a, k) == reference(a, k), (a, k)


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "a, k",
    [
        ([], 1),
        ([0], 1),
        ([5], 1),
        ([5], 2),
        ([0, 5], 1),
        ([5, 0], 1),
        ([0, 0, 3], 1),
        ([2, 0, 3, 4], 2),
        ([2, 3, 0, 4], 2),
        ([1, 1, 1], 3),
        ([7, 0, 0, 7], 2),
    ],
)
def test_edge_cases_match_the_reference(a, k):
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, k)) == ("ok", reference(a, k)), (name, a, k)


@pytest.mark.parametrize(
    "a, k",
    [
        ([2, 3], 0),
        ([2, 3], -1),
        ([2.0, 3], 1),
        ((2, 3), 1),
        ([True, 3], 1),
        ([2, 3], True),
        ([-2, -3], 2),
    ],
)
def test_out_of_domain_keeps_the_reference_form(a, k):
    slow = acl.run_safe(lib("max_window_product_scan"), (a, k))
    for name in impls(False):
        assert acl.run_safe(lib(name), (a, k)) == slow, (name, a, k)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # the zero leaves the window at i = 1, but the product it zeroed never recovers
    assert lib("max_window_product_sticky_zero_decoy")([0, 5], 1) == 0
    assert reference([0, 5], 1) == 5
    assert lib("max_window_product_sticky_zero_decoy")([5, 0], 1) == reference([5, 0], 1)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_8_digits_and_long_windows():
    fast = lib("max_window_product_running")
    digits = [int(c) for c in str(7**400)]
    for k in (1, 4, 13, 50, len(digits) - 1, len(digits)):
        assert fast(digits, k) == reference(digits, k), k
    # zeros at both ends of a window of maximal width
    a = [0] + [9] * 30 + [0]
    assert fast(a, 30) == 9**30 and fast(a, 31) == 0


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "max_window_product_scan")
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library max_window_product_running"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [([], 1), ([3, 0, 2, 5], 2), ([9, 9, 8, 9, 0, 1], 3)]:
        assert namespace["max_window_product_scan"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("max_window_product_scan"), lib("max_window_product_running")
    t0 = time.perf_counter()
    expected = slow(*([(i * 7) % 9 + 1 for i in range(3000)], 1500))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*([(i * 7) % 9 + 1 for i in range(3000)], 1500))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
