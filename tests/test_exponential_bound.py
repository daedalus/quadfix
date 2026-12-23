"""The exponential label: `O(2^n)` in the static bound, ranked above every power of n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl
from quadfix.air import ENUMERATION_CAVEAT, WHILE_CAVEAT, CallGraph, ts_parse
from quadfix.growth import bound_rank, degree, hides_work, is_exponential
from quadfix.sarif import RULE_QUADRATIC, to_sarif_many
from quadfix.targets import discover_functions

LOOP = "def f(a, n, k):\n    for m in {header}:\n        g(m)\n"
PRODUCT = LOOP.replace("    for", "    from itertools import product\n    for", 1)
FIB = "def fib(n):\n    return n if n < 2 else fib(n - 1) + fib(n - 2)\n"


def bounds(src: str) -> dict:
    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    return {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}


EXPONENTIAL = {
    "fibonacci": (FIB.replace("fib", "f"), "O(2^n)"),
    "take or skip": (
        "def f(a, i=0):\n    return max(f(a, i + 1), a[i] + f(a, i + 1)) if i < len(a) else 0",
        "O(2^n)",
    ),
    "power tower": (
        "def f(a, k):\n    t = a\n    for _ in range(k):\n        t = a ** t\n    return t",
        "O(k*2^k)",
    ),
    "every order": (LOOP.format(header="permutations(a)"), "O(2^n)"),
    "every word": (PRODUCT.format(header="product('ab', repeat=k)"), "O(2^k)"),
    "every subset": (LOOP.format(header="range(1 << len(a))"), "O(2^n)"),
    "power of two": (LOOP.format(header="range(2 ** k)"), "O(2^k)"),
    "from one": (LOOP.format(header="range(1, (1 << k) - 1)"), "O(2^k)"),
    "times a size": (LOOP.format(header="range(k * (1 << n))"), "O(k*2^n)"),
    "exponent through a name": (
        "def f(a):\n    n = len(a)\n    for m in range(1 << n):\n        g(m)",
        "O(2^n)",
    ),
    "limit through a name": (
        "def f(a):\n    n = len(a)\n    full = 1 << n\n    for m in range(full):\n        g(m)",
        "O(2^n)",
    ),
    "subsets times items": (
        "def f(a):\n    n = len(a)\n    for m in range(1 << n):\n        for i in range(n):\n            g(m, i)",
        "O(n*2^n)",
    ),
}  # fmt: skip

POLYNOMIAL = {
    "constant power": LOOP.format(header="range(1 << 16)"),
    "bits of a number": LOOP.format(header="range(1 << n.bit_length())"),
    "halving": LOOP.format(header="range(n >> 1)"),
    "exponent halved": LOOP.format(header="range(1 << (n >> 3))"),
    "square": LOOP.format(header="range(n ** 2)"),
    "pairs": LOOP.format(header="combinations(a, 2)"),
    "unknown width": LOOP.format(header="combinations(a, k)"),
    "level of a transform": (
        "def f(a):\n    for level in range(9):\n        for i in range(1 << level):\n            g(i)"
    ),
    "log through a name": (
        "def f(a):\n    b = len(a).bit_length()\n    for i in range(1 << b):\n        g(i)"
    ),
    "limit bound twice": (
        "def f(a, n):\n    m = 1 << n\n    m = 7\n    for i in range(m):\n        g(i)"
    ),
    "memoized": "def f(n, memo):\n    if n not in memo:\n        memo[n] = f(n - 1, memo) + f(n - 2, memo)\n    return memo[n]",
}  # fmt: skip


@pytest.mark.parametrize("name", EXPONENTIAL)
def test_exponential_code_is_labelled(name):
    src, bound = EXPONENTIAL[name]
    air = bounds(src)["f"]
    assert air.bound == bound
    assert is_exponential(air.bound)
    assert air.inherited is None


@pytest.mark.parametrize("name", POLYNOMIAL)
def test_falsification_polynomial_code_is_not(name):
    air = bounds(POLYNOMIAL[name])["f"]
    assert not is_exponential(air.bound), air


WHILE = "def f(a, n, ok):\n    full = 1 << n\n    m = 0\n    while {test}:\n        g(m)\n        {step}\n    return m\n"
COUNTS_TO_A_POWER = [
    ("m < 1 << n", "m += 1"),
    ("m < (1 << n)", "m = m + 1"),
    ("m <= (1 << n) - 1", "m += 1"),
    ("(1 << n) > m", "m += 2"),
    ("m != 2 ** n", "m += 1"),
    ("m < full", "m += 1"),
    ("ok and m < 1 << n", "m += 1"),
    ("m < 1 << n", "if ok:\n            m += 1\n            continue\n        m += 2"),
]
OTHER_WHILES = [
    ("m < 1 << n", "m <<= 1"),  # n steps
    ("m < 1 << n", "m *= 2"),
    ("m < 1 << n", "m += m + 1"),
    ("m < 1 << n", "m += n"),  # a step of unknown size
    ("m < 1 << n", "m += 1\n        m *= 2"),
    ("m < 1 << n", "m += 1\n        n -= 1"),  # the limit comes closer
    ("m < full", "m += 1\n        full >>= 1"),
    ("m < 1 << n", "m = g(m)"),
    ("m < 1 << 16", "m += 1"),
    ("m < 1 << n.bit_length()", "m += 1"),
    ("1 << m < n", "m += 1"),  # log n steps
    ("ok or m < 1 << n", "g(n)"),
]


@pytest.mark.parametrize(("test", "step"), COUNTS_TO_A_POWER)
def test_while_that_counts_to_a_power(test, step):
    air = bounds(WHILE.format(test=test, step=step))["f"]
    assert air.bound == "O(2^n)"
    assert not any(WHILE_CAVEAT in u for u in air.uncertainties)  # the count is known


@pytest.mark.parametrize(("test", "step"), OTHER_WHILES)
def test_falsification_other_whiles_are_not(test, step):
    air = bounds(WHILE.format(test=test, step=step))["f"]
    assert not is_exponential(air.bound), air


@pytest.mark.parametrize(
    ("step", "ratio"), [("m += 1", 2.0), ("m += m + 1", 1.0)], ids=["flagged", "control"]
)
def test_the_claim_one_more_bit_doubles_the_steps(step, ratio):
    src = WHILE.format(test="m < 1 << n", step=step).replace("g(m)", "a[0]")
    fn = acl.load(src, "test:while")
    lines = [acl.line_cost(fn, ([0], n, True)) for n in (10, 11)]
    assert lines[1] / lines[0] == pytest.approx(ratio, rel=0.15)
    assert is_exponential(bounds(src)["f"].bound) == (ratio > 1)


def test_a_while_over_masks_reaches_its_caller():
    src = WHILE.format(test="m < 1 << n", step="m += 1") + "def g2(k):\n    return f([], k, 1)\n"
    assert bounds(src)["g2"].bound == "O(2^k)"


def test_a_nested_while_on_the_same_counter_counts_once():
    src = WHILE.format(test="m < full", step="while m < full and a[m]:\n            m += 1")
    assert bounds(src)["f"].bound == "O(n*2^n)"


def test_factorials_and_towers_say_lower_bound():
    for name in ("every order", "power tower"):
        air = bounds(EXPONENTIAL[name][0])["f"]
        assert any(ENUMERATION_CAVEAT in u for u in air.uncertainties)
        assert not any("n^2" in u for u in air.uncertainties)


def test_rank_is_above_every_power():
    order = ["O(1)", "O(n)", "O(n^2)", "O(n^16)", "O(2^n)", "O(n*2^n)", "O(2^n*2^n)"]
    ranks = [bound_rank(b) for b in order]
    assert ranks == sorted(ranks) and len(set(ranks)) == len(ranks)
    assert degree("O(2^k)") > degree("~n^2")
    assert not is_exponential("O(n^16)") and not is_exponential("suppressed")


def test_callers_get_the_label():
    src = (
        FIB + "def once(m):\n    return fib(m)\n"
        "def loop(a, m):\n    return [fib(m) for x in a]\n"
        "def fixed(x):\n    return x + fib(10)\n"
        "def masks(k):\n    return [m for m in range(1 << k)]\n"
        "def calls(size):\n    return masks(size)\n"
    )
    found = bounds(src)
    assert found["once"].bound == "O(2^m)"
    assert found["once"].inherited == "fib"  # one finding, in fib
    assert found["loop"].bound == "O(n*2^m)"
    assert found["loop"].inherited is None
    assert degree(found["fixed"].bound) == 0  # control: constant work
    assert found["calls"].bound == "O(2^size)"


def test_the_longest_polynomial_does_not_hide_it():
    nested = "".join(f"{'    ' * (d + 1)}for x{d} in a:\n" for d in range(5))
    src = f"def f(a, n):\n{nested}{'    ' * 6}g()\n    for m in range(1 << n):\n        g(m)\n"
    assert bounds(src)["f"].bound == "O(2^n)"


@pytest.mark.parametrize(
    ("bound", "label", "hidden"),
    [
        ("O(n^2)", "~n", True),
        ("O(n^3)", "~n^2", True),
        ("O(2^n)", "~n", True),
        ("O(2^n)", "~n^2", False),  # the steepest label there is: nothing left to time
        ("O(n)", "~n", False),
    ],
)
def test_hides_work(bound, label, hidden):
    assert hides_work(bound, label) is hidden


def test_report_and_sarif_carry_the_label():
    opts = argparse.Namespace(function=None, run=False, rewrite=None, input_gen=None)
    report = acl.analyze_program("t.py", FIB, opts)
    assert report["functions"][0]["estimated_bound"] == "O(2^n)"
    results = to_sarif_many([report])["runs"][0]["results"]
    assert [r["ruleId"] for r in results] == [RULE_QUADRATIC]
    assert "O(2^n)" in results[0]["message"]["text"]


def test_adversarial_exponent_chains_finish():
    # names bound to each other, and a long exponent
    names = "".join(f"    x{i} = x{i + 1}\n" for i in range(2000))
    src = f"def f(n):\n{names}    x2000 = x0\n    for m in range(1 << x0):\n        g(m)\n"
    long = LOOP.format(header=f"range(1 << ({' + '.join(['n'] * 1500)}))")
    start = time.perf_counter()
    assert not is_exponential(bounds(src)["f"].bound)
    assert bounds(long)["f"].bound == "O(2^n)"
    assert time.perf_counter() - start < 10
