"""Tests for power_of_two_with_prefix: the n-th j < limit whose 2^j starts with the digits of L, -1 if fewer (Euler 686)."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl

SPEC = "power_of_two_with_prefix"
SURFACE = {
    "file_form": (
        "def f(L, n, limit):\n"
        "    j = 0\n"
        "    c = 0\n"
        "    while j < limit:\n"
        "        N = 1 << j\n"
        "        sL = str(L)\n"
        "        if str(N)[: len(sL)] == sL:\n"
        "            c += 1\n"
        "            if c == n:\n"
        "                return j\n"
        "        j += 1\n"
        "    return -1\n"
    ),
    "startswith": (
        "def f(L, n, limit):\n"
        "    p = 1\n"
        "    for j in range(limit):\n"
        "        if str(p).startswith(str(L)):\n"
        "            n -= 1\n"
        "            if n == 0:\n"
        "                return j\n"
        "        p *= 2\n"
        "    return -1\n"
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


def reference(prefix, n, limit):
    # independent of the oracle and of the library (Rule 27): keep 2^j as a decimal digit
    # list, doubled in place with a carry, and compare its leading digits
    if prefix < 1:
        return -1
    target = [int(c) for c in str(prefix)]
    digits = [1]  # most significant first
    for j in range(max(limit, 0)):
        if digits[: len(target)] == target:
            n -= 1
            if n == 0:
                return j
        carry = 0
        for i in range(len(digits) - 1, -1, -1):
            carry, digits[i] = divmod(2 * digits[i] + carry, 10)
        if carry:
            digits.insert(0, carry)
    return -1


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
    "prefix, n, limit, expected",
    [
        (1, 1, 1, 0),
        (1, 2, 4, -1),
        (1, 2, 5, 4),
        (2, 1, 9, 1),
        (9, 1, 99, 53),
        (10, 1, 99, 10),
        (12, 1, 99, 7),
        (12, 2, 99, 80),
        (99, 1, 99, 93),
        (0, 1, 99, -1),
        (5, 0, 99, -1),
    ],
)
def test_oracle_values_by_hand(prefix, n, limit, expected):
    # 2^10 = 1024, 2^53 = 9007199254740992; Euler 686: p(12, 2) = 80
    assert acl.oracle_power_of_two_with_prefix(prefix, n, limit) == expected


def test_oracle_matches_the_independent_reference():
    for prefix in range(-1, 130, 7):
        for n in (0, 1, 2, 3):
            for limit in (0, 9, 400):
                expected = reference(prefix, n, limit)
                assert acl.oracle_power_of_two_with_prefix(prefix, n, limit) == expected, (
                    prefix,
                    n,
                    limit,
                )


# -- edge cases (Rule 29) ----------------------------------------------------
@pytest.mark.parametrize(
    "prefix, n, limit",
    [
        (1, 1, 0),
        (1, 1, 1),
        (1, 2, 4),
        (1, 2, 5),
        (2, 1, 9),
        (4, 1, 3),
        (9, 1, 54),
        (9, 1, 53),
        (10, 1, 99),
        (99, 1, 99),
        (100, 1, 999),
        (1024, 1, 999),
        (1025, 1, 999),
        (0, 1, 50),
        (-1, 1, 50),
        (7, 0, 50),
        (7, -1, 50),
        (7, 1, -5),
    ],
)
def test_edge_cases_match_the_reference(prefix, n, limit):
    for name in impls(False):
        assert acl.run_safe(lib(name), (prefix, n, limit)) == ("ok", reference(prefix, n, limit)), (
            name,
            prefix,
            n,
            limit,
        )


@pytest.mark.parametrize(
    "prefix, n, limit", [("12", 1, 99), (12, 1.0, 99), (12, True, 99), ("1", 2, 9), (12, 1, 99.5)]
)
def test_out_of_domain_keeps_the_reference_form(prefix, n, limit):
    slow = acl.run_safe(lib("power_of_two_with_prefix_str"), (prefix, n, limit))
    for name in impls(False):
        assert acl.run_safe(lib(name), (prefix, n, limit)) == slow, (name, prefix, n, limit)


# -- falsification: each decoy is kept for a minimal counterexample ----------


def test_decoy_fails_on_its_counterexample():
    # 2^0 = 1 is the first power of two starting with 1
    assert lib("power_of_two_with_prefix_from_one_decoy")(1, 1, 10) == 4
    assert reference(1, 1, 10) == 0
    assert lib("power_of_two_with_prefix_from_one_decoy")(2, 1, 10) == reference(2, 1, 10)


# -- adversarial -------------------------------------------------------------


def test_adversarial_euler_686_and_near_boundary_prefixes():
    fast = lib("power_of_two_with_prefix_log")
    assert fast(123, 45, 10**6) == 12710  # Euler 686's example
    assert fast(123, 45, 12710) == -1 and fast(123, 45, 12711) == 12710
    # a power of two as the prefix puts a match on the lower bound itself; 2^j - 1 just below it
    for prefix in (1024, 1023, 8192, 8191, 65536, 65535):
        for n in (1, 2):
            assert fast(prefix, n, 3000) == reference(prefix, n, 3000), (prefix, n)


def test_adversarial_every_tier_agrees():
    # past j = 10^9 the float is not trusted: the decimal and big-int tiers decide alone; a
    # copy of the replacement with the float tier cut off must still match the reference
    src = next(s for n, _s, _d, s in acl.LIBRARY_SOURCES if n == "power_of_two_with_prefix_log")
    no_float = acl.load(src.replace("if j <= 10**9 and", "if False and"), "test:no_float")
    no_decimal = acl.load(
        src.replace("if j <= 10**9 and", "if False and").replace(
            "if j <= 10**20 and", "if False and"
        ),
        "test:no_decimal",
    )
    for prefix, n in ((1, 3), (7, 2), (12, 2), (31, 1), (100, 1)):
        expected = reference(prefix, n, 500)
        assert no_float(prefix, n, 500) == no_decimal(prefix, n, 500) == expected, (prefix, n)


# -- wiring: --run identifies it, measures it, rewrites it --------------------
@pytest.mark.parametrize("form", sorted(SURFACE))
def test_run_identifies_the_surface_form(form):
    report = acl.analyze_program("t.py", SURFACE[form], opts())
    assert report["functions"][-1]["dynamic"]["identified_as"] == SPEC


def test_run_rewrites_the_slow_form(tmp_path):
    out = tmp_path / "fast.py"
    source = next(
        s for n, _spec, _d, s in acl.LIBRARY_SOURCES if n == "power_of_two_with_prefix_str"
    )
    report = acl.analyze_program("t.py", source.strip() + "\n", opts(rewrite=str(out)))
    dyn = report["functions"][-1]["dynamic"]
    assert dyn["identified_as"] == SPEC
    assert dyn["replacement"]["origin"] == "library power_of_two_with_prefix_log"
    namespace = {}
    exec(compile(out.read_text(), "fast.py", "exec"), namespace)  # noqa: S102
    for args in [(1, 1, 5), (12, 2, 100), (7, 3, 100), (7, 3, 10)]:
        assert namespace["power_of_two_with_prefix_str"](*args) == reference(*args), args


def test_fast_is_faster_on_a_large_input():
    slow, fast = lib("power_of_two_with_prefix_str"), lib("power_of_two_with_prefix_log")
    t0 = time.perf_counter()
    expected = slow(*(1, 900, 3000))
    t_slow = time.perf_counter() - t0
    t0 = time.perf_counter()
    got = fast(*(1, 900, 3000))
    t_fast = time.perf_counter() - t0
    assert got == expected
    assert t_fast < t_slow
