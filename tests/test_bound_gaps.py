"""Costs the static bound used to drop: nested helpers, `range(n * n)`, enumerators.

Found by comparing AIR bounds with counted lines over the library
(tools/tree_pipeline/crosscheck.py). Every rule has a control that must stay
linear: a rule that is too eager would report fast code as quadratic.
"""

from __future__ import annotations

import pytest

import quadfix.acl as acl
from quadfix.library import LIBRARY_SOURCES

SOURCES = {name: src for name, _spec, _decoy, src in LIBRARY_SOURCES}
RECURSIVE_CAVEAT = "the bound ignores the recursion"
LOWER_BOUND = "a lower bound"


def caveated(air, text: str) -> bool:
    return any(text in u for u in air.uncertainties)


# -- nested helpers ------------------------------------------------------------

HELPER_COUNTS = {
    "closure loop per iteration": (
        "def f(a):\n    def total(v):\n        t = 0\n        for x in a:\n            t += x * v\n"
        "        return t\n    return [total(v) for v in a]",
        "O(n^2)",
    ),
    "one call outside loops": (
        "def f(a):\n    def total():\n        t = 0\n        for x in a:\n            t += x\n"
        "        return t\n    return total()",
        "O(n)",
    ),
    "argument names the extent": (
        "def f(a, k):\n    def spin(m):\n        t = 0\n        for i in range(m):\n            t += i\n"
        "        return t\n    return [spin(k) for x in a]",
        "O(n*k)",
    ),
    "hidden cost in the helper": (
        "def f(a):\n    def hits(b):\n        t = 0\n        for x in b:\n            t += a.count(x)\n"
        "        return t\n    return hits(a)",
        "O(n^2)",
    ),
    "helper calls its own helper": (
        "def f(a):\n    def outer():\n        def inner():\n            for x in a:\n                pass\n"
        "        for y in a:\n            inner()\n    outer()",
        "O(n^2)",
    ),
}

HELPER_FREE = {
    "constant range": "def f(a):\n    def h(x):\n        t = 0\n        for d in range(9):\n            t += d\n        return t\n    return [h(x) for x in a]",
    "literal argument": "def f(a):\n    def h(k):\n        t = 0\n        for d in range(k):\n            t += d\n        return t\n    return [h(3) for x in a]",
    "part of the loop variable": "def f(rows):\n    def h(r):\n        t = 0\n        for c in r:\n            t += c\n        return t\n    return [h(row) for row in rows]",
    "short while walk (union-find)": "def f(a):\n    p = list(a)\n    def find(x):\n        while p[x] != x:\n            x = p[x]\n        return x\n    return [find(x) for x in a]",
    "called once, then return": "def f(a):\n    def h():\n        for x in a:\n            pass\n    for y in a:\n        return h()\n",
    "never called": "def f(a):\n    def h():\n        for x in a:\n            for y in a:\n                pass\n    for x in a:\n        pass\n    return h",
    "name rebound": "def f(a, g):\n    def h(x):\n        for y in a:\n            pass\n    h = g\n    return [h(x) for x in a]",
    "decorated (may be cached)": "def f(a):\n    @cache\n    def h():\n        return [x for x in a]\n    return [h() for x in a]",
}


@pytest.mark.parametrize("name", HELPER_COUNTS)
def test_regression_nested_helper_cost_reaches_the_caller(name):
    src, bound = HELPER_COUNTS[name]
    air = acl.extract_air(src)
    assert air.bound == bound, air
    assert caveated(air, "counted per call")


@pytest.mark.parametrize("name", HELPER_FREE)
def test_nested_helper_controls_stay_linear(name):
    air = acl.extract_air(HELPER_FREE[name])
    assert air.bound == "O(n)", air


@pytest.mark.parametrize(
    "name", ["subset_sum_rec", "partition_count_rec", "largest_divisible_enum"]
)
def test_regression_recursive_helper_caveat_reaches_the_caller(name):
    assert caveated(acl.extract_air(SOURCES[name]), RECURSIVE_CAVEAT)


def test_recursive_caveat_through_two_levels_and_decorators():
    src = (
        "def f(n):\n    def mid():\n        @cache\n        def rec(k):\n"
        "            return rec(k - 1) if k else 0\n        return rec(n)\n    return mid()"
    )
    assert caveated(acl.extract_air(src), RECURSIVE_CAVEAT)


def test_uncalled_recursive_helper_adds_no_caveat():
    src = "def f(n):\n    def rec(k):\n        return rec(k - 1) if k else 0\n    return rec"
    assert not caveated(acl.extract_air(src), RECURSIVE_CAVEAT)


def test_adversarial_deep_helper_nesting_finishes():
    # each level calls the next: analysed once per level, no exponential re-analysis
    depth = 60
    lines = ["def f(a):"]
    for i in range(depth):
        lines.append("    " * (i + 1) + f"def h{i}():")
    lines.append("    " * (depth + 1) + "for x in a: pass")
    for i in reversed(range(depth)):
        lines += ["    " * (i + 1) + f"h{i}()"] * 2
    assert acl.extract_air("\n".join(lines)).bound == "O(n)"


# -- products in range() -------------------------------------------------------

RANGES = {
    "n * n": "O(n^2)",
    "n**2": "O(n^2)",
    "n * n, 0, -1": "O(n^2)",
    "0, n * k": "O(n*k)",
    "(n * n) // 2": "O(n^2)",
    "n * n + 1": "O(n^2)",
    "1 + n * n": "O(n^2)",
    # controls: one factor
    "n": "O(n)",
    "2 * n": "O(n)",
    "n // 2 + 1": "O(n)",
    "n**1": "O(n)",
    "n * n, n * n + n": "O(n)",
    "0, n * n, n": "O(n)",
    "n * n, n + 1, n": "O(n)",
}


@pytest.mark.parametrize("args", RANGES)
def test_regression_range_product_multiplies(args):
    air = acl.extract_air(f"def f(n, k):\n    for i in range({args}):\n        pass")
    assert air.bound == RANGES[args], air


def test_adversarial_long_range_expression_does_not_recurse():
    terms = 1500
    src = f"def f(n):\n    for i in range({' + '.join(['n'] * terms)}):\n        pass"
    assert acl.extract_air(src).bound == "O(n)"


# -- itertools enumerators -----------------------------------------------------

ENUMERATIONS = {
    "combinations(a, 2)": ("O(n^2)", False),
    "combinations(a, r=3)": ("O(n^3)", False),
    "product(a, a)": ("O(n^2)", False),
    "product(a, repeat=3)": ("O(n^3)", False),
    "permutations(a)": ("O(2^n)", True),
    "combinations(a, k)": ("O(n^2)", True),
    "enumerate(combinations(a, 2))": ("O(n^2)", False),
    # controls: one pass, or a constant number of tuples
    "combinations(a, 1)": ("O(n)", False),
    "product(a)": ("O(n)", False),
}


@pytest.mark.parametrize("call", ENUMERATIONS)
def test_regression_enumerator_counts_in_the_bound(call):
    bound, lower = ENUMERATIONS[call]
    src = (
        "def f(a, k):\n    from itertools import combinations, permutations, product\n"
        f"    for p in {call}:\n        a[0]"
    )
    air = acl.extract_air(src)
    assert air.bound == bound, air
    assert caveated(air, LOWER_BOUND) is lower


def test_enumerator_outside_a_loop_header_counts():
    src = "def f(a):\n    from itertools import combinations\n    return max(combinations(a, 2))"
    assert acl.extract_air(src).bound == "O(n^2)"


def test_enumerator_inside_a_loop_multiplies():
    src = (
        "def f(a):\n    from itertools import combinations\n"
        "    for x in a:\n        for p in combinations(a, 2):\n            pass"
    )
    assert acl.extract_air(src).bound == "O(n^3)"


def test_constant_enumeration_adds_nothing():
    src = (
        "def f(a):\n    from itertools import product\n"
        "    for x in a:\n        for p in product((0, 1), repeat=2):\n            pass"
    )
    assert acl.extract_air(src).bound == "O(n)"


def test_silent_library_underreports_are_gone():
    # the impls the cross-check found, by name; each is quadratic or worse when run
    for name in (
        "spiral_matrix_sum",
        "coprime_pair_count_pairs",
        "clp_scan",
        "articulation_rescan",
    ):
        air = acl.extract_air(SOURCES[name])
        assert "^" in air.bound, (name, air.bound)


def test_adversarial_odd_integer_literals_do_not_crash():
    # the grammar accepts spellings int() refuses: read as an unknown width
    for literal in ("2j", "08", "10L"):
        src = f"def f(a, n):\n    for p in combinations(a, {literal}):\n        pass\n    for i in range(n**{literal}):\n        pass"
        assert acl.extract_air(src).bound.startswith("O(")
