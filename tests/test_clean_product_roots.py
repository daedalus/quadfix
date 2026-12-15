"""Tests for clean_product_roots: prod(xs) mod P recovered from the root-sum."""

from __future__ import annotations

import argparse
import itertools

import pytest

import quadfix.acl as acl
from quadfix.growth import measure_growth

SPEC = "clean_product_roots"
SOURCE_ROOTS = (
    "def clean_product(values, junk, p):\n"
    "    root = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(1, p)}) == p - 1)\n"
    "    total = 0\n"
    "    power = 1\n"
    "    for _ in range(p - 1):\n"
    "        power = power * root % p\n"
    "        value = 1\n"
    "        for x, tau in zip(values, junk):\n"
    "            value = value * (power * tau + x) % p\n"
    "        total = (total - value) % p\n"
    "    return total\n"
)
SURFACE = {"roots": SOURCE_ROOTS}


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


def namespace_of(source):
    namespace = {}
    exec(compile(source, "t.py", "exec"), namespace)  # noqa: S102
    return namespace


def running_product(xs, p):
    # independent of the library: the value from the definition
    value = 1
    for x in xs:
        value = value * x % p
    return value


def primitive_root(p):
    # independent of the library: smallest g whose powers hit every unit
    return next(g for g in range(2, p) if {pow(g, k, p) for k in range(p - 1)} == set(range(1, p)))


# -- control first: the oracle against itself must pass (Rule 19) -------------
def test_oracle_passes_its_own_spec():
    cex, checked = acl.SPECS[SPEC].verify(acl.SPECS[SPEC].oracle)
    assert cex is None and checked >= 1


def test_library_passes_and_decoys_fail():
    assert impls(False) and impls(True)
    for name in impls(False):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is None, name
    for name in impls(True):
        assert acl.SPECS[SPEC].verify(lib(name))[0] is not None, name


# -- oracle by hand, from the definition (Rule 27) -----------------------------
@pytest.mark.parametrize(
    "xs, taus, p, expected",
    [
        ([], [], 5, 1),  # the empty product
        ([2], [0], 5, 2),
        ([2, 3], [1, 1], 5, 1),  # 6 mod 5
        ([0, 3], [2, 2], 7, 0),  # a zero factor
        ([1, 1], [0, 0], 3, 1),
    ],
)
def test_oracle_values_by_hand(xs, taus, p, expected):
    assert acl.oracle_clean_product_roots(xs, taus, p) == expected


# -- the identity itself, derived without the library (Rule 27) ------------------
@pytest.mark.parametrize("p", [3, 5, 7, 11])
def test_negated_root_sum_recovers_the_product_for_every_tau(p):
    root = primitive_root(p)
    t = min(2, p - 2)
    for xs in itertools.product(range(p), repeat=t):
        for taus in itertools.product(range(p), repeat=t):
            total = 0
            power = 1
            for _ in range(p - 1):
                power = power * root % p
                value = 1
                for x, tau in zip(xs, taus, strict=True):
                    value = value * (power * tau + x) % p
                total = (total - value) % p
            assert total == running_product(list(xs), p), (p, xs, taus)


def test_t_equals_p_minus_one_breaks_the_identity():
    # t = P - 1 factors are one past Lemma 7's guard: the full subsets no
    # longer cancel, so tau reaches the answer
    p, root = 3, 2
    xs = [1, 1]

    def total(taus):
        acc = 0
        power = 1
        for _ in range(p - 1):
            power = power * root % p
            value = 1
            for x, tau in zip(xs, taus, strict=True):
                value = value * (power * tau + x) % p
            acc = (acc - value) % p
        return acc

    assert total([0, 0]) == 1  # zero junk: accidentally right
    assert total([1, 1]) == 2 != 1  # the junk reaches the answer


# -- edge cases (Rule 29): empty, single, zero factor, bool leaves, big prime ----
@pytest.mark.parametrize("name", ["clean_product_roots", "clean_product_direct"])
def test_edge_cases(name):
    fn = lib(name)
    assert acl.run_safe(fn, ([], [], 3)) == ("ok", 1)
    assert acl.run_safe(fn, ([2], [0], 3)) == ("ok", 2)
    assert acl.run_safe(fn, ([0, 2], [1, 1], 5)) == ("ok", 0)
    assert acl.run_safe(fn, ([True, True], [0, 0], 3)) == ("ok", 1)  # 1 == True
    assert acl.run_safe(fn, ([4, 4], [3, 3], 101)) == ("ok", 16)  # 4^2


# -- falsification: each decoy is kept for a reason ----------------------------
def test_decoys_fail_on_their_counterexamples():
    assert acl.oracle_clean_product_roots([1, 1], [0, 0], 3) == 1
    assert lib("clean_product_nosign_decoy")([1, 1], [0, 0], 3) == 2  # sum is -1 without the sign
    assert lib("clean_product_short_decoy")([1, 1], [0, 0], 3) == 2  # one term of two


# -- adversarial: the taus never reach the answer, in any implementation --------
def test_tau_never_changes_any_implementation():
    xs = [2, 4, 3, 5]
    for name in impls(False):
        results = {lib(name)(xs, list(taus), 7) for taus in itertools.product(range(7), repeat=4)}
        assert results == {running_product(xs, 7)}, name


# -- wiring: --run identifies the root-sum form and rewrites it ----------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    fn = next(f for f in report["functions"] if f["name"] == "clean_product")
    assert fn["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_root_sum_to_the_running_product(tmp_path):
    out = tmp_path / "fast.py"
    report = acl.analyze_program("t.py", SOURCE_ROOTS, opts(rewrite=str(out)))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library clean_product_direct"
    namespace = namespace_of(out.read_text())
    assert namespace["clean_product"]([2, 3], [0, 0], 5) == 1
    assert namespace["clean_product"]([4], [0], 7) == 4


# -- growth: P - 1 products of t terms is quadratic, one running product linear --
def test_growth_slow_quadratic_fast_linear():
    spec = acl.SPECS[SPEC]
    slow = measure_growth(lib("clean_product_roots"), spec, [50, 100, 200, 400])
    fast = measure_growth(lib("clean_product_direct"), spec, [50, 100, 200, 400])
    assert slow.label == "~n^2"
    assert fast.label == "~n"
