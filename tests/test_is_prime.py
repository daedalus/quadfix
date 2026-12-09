"""Tests for is_prime: trial division to n-1 vs to sqrt(n)."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "is_prime"
SOURCE_TRIAL = (
    "def prime(n):\n"
    "    if n < 2:\n"
    "        return False\n"
    "    d = 2\n"
    "    while d < n:\n"
    "        if n % d == 0:\n"
    "            return False\n"
    "        d += 1\n"
    "    return True\n"
)
SOURCE_SQRT = (
    "def prime(n):\n"
    "    if n < 2:\n"
    "        return False\n"
    "    d = 2\n"
    "    while d * d <= n:\n"
    "        if n % d == 0:\n"
    "            return False\n"
    "        d += 1\n"
    "    return True\n"
)
SOURCE_WHEEL = (
    "def prime(n):\n"
    "    if n < 2:\n"
    "        return False\n"
    "    if n < 4:\n"
    "        return True\n"
    "    if n % 2 == 0 or n % 3 == 0:\n"
    "        return False\n"
    "    i = 5\n"
    "    while i * i <= n:\n"
    "        if n % i == 0 or n % (i + 2) == 0:\n"
    "            return False\n"
    "        i += 6\n"
    "    return True\n"
)
SURFACE = {
    "trial": SOURCE_TRIAL,
    "sqrt": SOURCE_SQRT,
    "wheel": SOURCE_WHEEL,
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
        time_sizes=[32, 64, 128, 256],
        budget=3_000_000,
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


# -- oracle by hand, from the definition (Rule 27) ---------------------------
@pytest.mark.parametrize(
    "n, expected",
    [
        (0, False),
        (1, False),
        (2, True),
        (3, True),
        (4, False),
        (9, False),
        (25, False),
        (29, True),
        (49, False),
        (97, True),
        (563, True),
        (561, False),  # 3 * 11 * 17
    ],
)
def test_oracle_values_by_hand(n, expected):
    assert acl.oracle_is_prime(n) is expected


# -- edge cases (Rule 29): 0, 1, 2, squares, bools -----------------------------
@pytest.mark.parametrize(
    "n, expected",
    [
        (0, False),
        (1, False),
        (2, True),
        (121, False),  # 11^2
        (127, True),
        (True, False),  # True == 1
    ],
)
def test_edge_cases(n, expected):
    for name in impls(False):
        assert acl.run_safe(lib(name), (n,)) == ("ok", expected), (name, n)


# -- falsification: the {2,3,5}-only decoy is kept ------------------------------
def test_decoy_fails_on_its_counterexample():
    # 49 = 7^2 slips past the 2/3/5 tests: decoy says prime
    assert lib("is_prime_small_decoy")(49) is True
    assert acl.oracle_is_prime(49) is False


# -- wiring: --run identifies every user form ------------------------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "prime")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_trial_division_to_the_sqrt_form(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_TRIAL, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library is_prime_sqrt"
    namespace = namespace_of(out.read_text())
    assert namespace["prime"](97) is True
    assert namespace["prime"](49) is False
    assert namespace["prime"](1) is False


# -- growth: to n-1 is quadratic in size, to sqrt(n) is linear -------------------
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("is_prime_trial"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("is_prime_sqrt"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
