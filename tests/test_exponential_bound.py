"""The exponential label: `O(2^n)` in the static bound, ranked above every power of n."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl
from quadfix.air import (
    ENUMERATION_CAVEAT,
    SUBMASK_CAVEAT,
    WHILE_CAVEAT,
    CallGraph,
    ts_parse,
)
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
    "down to zero": (LOOP.format(header="range((1 << k) - 1, -1, -1)"), "O(2^k)"),
    "reversed": (LOOP.format(header="reversed(range(1 << k))"), "O(2^k)"),
    "numbered": (LOOP.format(header="enumerate(range(1 << k))"), "O(2^k)"),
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
    "constant power reversed": LOOP.format(header="reversed(range(1 << 16))"),
    "reversed list": LOOP.format(header="reversed(a)"),
    "square": LOOP.format(header="range(n ** 2)"),
    "pairs": LOOP.format(header="combinations(a, 2)"),
    "unknown width": LOOP.format(header="combinations(a, k)"),
    "level of a transform": (
        "def f(a):\n    for level in range(9):\n        for i in range(1 << level):\n            g(i)"
    ),
    "log through a name": (
        "def f(a):\n    b = len(a).bit_length()\n    for i in range(1 << b):\n        g(i)"
    ),
    "limit cut in place": (
        "def f(a, n):\n    m = 1 << n\n    m >>= n\n    for i in range(m):\n        g(i)"
    ),
    "exponent cut in place": (
        "def f(a, n):\n    n //= n\n    for i in range(1 << n):\n        g(i)"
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


DOWN = "def f(a, n, k, ok):\n    full = (1 << n) - 1\n    m = {start}\n    while {test}:\n        g(m)\n        {step}\n"
COUNTS_DOWN = [
    ("(1 << n) - 1", "m >= 0", "m -= 1"),
    ("1 << n", "m > 0", "m = m - 1"),
    ("2 ** n", "m", "m -= 1"),
    ("full", "m != 0", "m -= 1"),
    ("full", "0 < m", "m -= 2"),
    ("full", "ok and m", "m -= 1"),
    ("full", "m", "if ok:\n            m -= 1\n            continue\n        m -= 2"),
]
OTHER_COUNTDOWNS = [
    ("full", "m", "m >>= 1"),  # n steps
    ("full", "m", "m //= 2"),
    ("full", "m", "m &= m - 1"),
    ("full", "m", "m -= m & -m"),
    ("full", "m", "m -= k"),  # a step of unknown size
    ("full", "m", "m -= 1\n        m //= 2"),
    ("full", "m > full - 9", "m -= 1"),  # a few steps
    ("full", "m > k", "m -= 1"),  # k may be close
    ("full", "m < 9", "m -= 1"),
    ("full", "ok", "m -= 1"),
    ("(1 << 16) - 1", "m", "m -= 1"),
    ("(1 << n.bit_length()) - 1", "m", "m -= 1"),
    ("n", "m", "m -= 1"),
    ("full\n    m = 9", "m", "m -= 1"),  # which start is not clear
]


@pytest.mark.parametrize(("start", "test", "step"), COUNTS_DOWN)
def test_while_that_counts_down_from_a_power(start, test, step):
    air = bounds(DOWN.format(start=start, test=test, step=step))["f"]
    assert air.bound == "O(2^n)"
    assert not any(WHILE_CAVEAT in u for u in air.uncertainties)


@pytest.mark.parametrize(("start", "test", "step"), OTHER_COUNTDOWNS)
def test_falsification_other_countdowns_are_not(start, test, step):
    air = bounds(DOWN.format(start=start, test=test, step=step))["f"]
    assert not is_exponential(air.bound), air


def test_countdown_reaches_its_caller():
    src = DOWN.format(start="full", test="m", step="m -= 1")
    src += "def g2(size):\n    f([], size, 1, 1)\ndef g3(x):\n    f([], 9, x, 1)\n"
    found = bounds(src)
    assert found["g2"].bound == "O(2^size)"
    assert degree(found["g3"].bound) == 0  # control: a constant width


def test_submasks_of_masks_counted_down():
    step = "sub = m\n        while sub:\n            sub = (sub - 1) & m\n        m -= 1"
    assert bounds(DOWN.format(start="full", test="m", step=step))["f"].bound == "O(3^n)"


@pytest.mark.parametrize(
    ("step", "ratio"), [("m -= 1", 2.0), ("m >>= 1", 1.0)], ids=["flagged", "control"]
)
def test_the_claim_one_more_bit_doubles_the_countdown(step, ratio):
    src = DOWN.format(start="full", test="m", step=step).replace("g(m)", "a[0]")
    fn = acl.load(src, "test:down")
    lines = [acl.line_cost(fn, ([0], n, 1, 1)) for n in (10, 11)]
    assert lines[1] / lines[0] == pytest.approx(ratio, rel=0.15)
    assert is_exponential(bounds(src)["f"].bound) == (ratio > 1)


ENDLESS = "def f(a, n, k, ok):\n    full = (1 << n) - 1\n    m = {start}\n    while True:\n        {body}\n"
STOPS = [
    ("0", "if m >= 1 << n:\n            break\n        g(m)\n        m += 1"),
    ("0", "g(m)\n        m += 1\n        if m == 1 << n:\n            break"),
    ("0", "if m > full:\n            return a\n        m += 1"),
    ("0", "if full < m:\n            raise ValueError\n        m += 1"),
    ("0", "if not m < 1 << n:\n            break\n        m += 1"),
    ("0", "if ok or m >= 1 << n:\n            g(m)\n            break\n        m += 1"),
    ("0", "if m < 1 << n:\n            m += 1\n        else:\n            break"),
    (
        "0",
        "if m == k:\n            return m\n        if m > full:\n            break\n        m += 1",
    ),
    ("full", "if not m:\n            break\n        m -= 1"),
    ("full", "m -= 1\n        if m == 0:\n            break"),
    ("full", "if m < 0:\n            break\n        m -= 1"),
    ("full", "if m <= 0 or ok:\n            break\n        m -= 1"),
]
OTHER_STOPS = [
    ("0", "g(m)\n        m += 1"),  # nothing says when it stops
    ("0", "if ok:\n            break\n        m += 1"),
    ("0", "if m >= 1 << n:\n            g(m)\n        m += 1"),  # a test, but no exit
    ("0", "if m >= 1 << n:\n            continue\n        m += 1"),
    ("0", "if ok and m >= 1 << n:\n            break\n        m += 1"),  # may run past it
    ("0", "if ok:\n            if m > full:\n                break\n        m += 1"),
    ("0", "for i in a:\n            if m > full:\n                break\n        m += 1"),
    ("0", "if m < 1 << n:\n            break\n        m += 1"),  # stops at once
    ("0", "if m >= 1 << n:\n            break\n        m += m + 1"),  # n steps
    ("0", "if m >= 1 << 16:\n            break\n        m += 1"),
    ("0", "if m >= n:\n            break\n        m += 1"),
    ("0", "if m > full:\n            break\n        m += 1\n        full >>= 1"),
    ("0", "if m > full:\n            break\n        if m > 99:\n            break\n        m += 1"),
    (
        "0",
        "if m > full:\n            break\n        if m >= len(a):\n            break\n        m += 1",
    ),
    ("full", "if m:\n            break\n        m -= 1"),
    ("full", "if not m:\n            break\n        m >>= 1"),
    ("full", "if m < k:\n            break\n        m -= 1"),  # k may be close
    ("n", "if not m:\n            break\n        m -= 1"),
]


@pytest.mark.parametrize(("start", "body"), STOPS)
def test_endless_loop_that_stops_at_a_power(start, body):
    air = bounds(ENDLESS.format(start=start, body=body))["f"]
    assert air.bound == "O(2^n)"
    assert not any(WHILE_CAVEAT in u for u in air.uncertainties)


@pytest.mark.parametrize(("start", "body"), OTHER_STOPS)
def test_falsification_other_endless_loops_are_not(start, body):
    air = bounds(ENDLESS.format(start=start, body=body))["f"]
    assert not is_exponential(air.bound), air


@pytest.mark.parametrize(("start", "body"), [STOPS[0], STOPS[8]], ids=["up", "down"])
def test_endless_loop_reaches_its_caller(start, body):
    src = ENDLESS.format(start=start, body=body)
    src += "def g2(size):\n    f([], size, 1, 1)\ndef g3(x):\n    f([], 9, x, 1)\n"
    found = bounds(src)
    assert found["g2"].bound == "O(2^size)"
    assert degree(found["g3"].bound) == 0  # control: a constant width


@pytest.mark.parametrize("small", ["m < 99", "i < len(a)"])
def test_regression_smaller_limit_wins_in_any_order(small):
    step = "m += 1\n        i += 1"
    for test in (f"{small} and m < full", f"m < full and {small}"):
        src = WHILE.format(test=test, step=step).replace("    while", "    i = 0\n    while")
        assert not is_exponential(bounds(src)["f"].bound), test
    src = WHILE.format(test="m < full", step=step)
    assert is_exponential(bounds(src)["f"].bound)  # control: no smaller limit


@pytest.mark.parametrize(
    ("step", "ratio"), [("m += 1", 2.0), ("m += m + 1", 1.0)], ids=["flagged", "control"]
)
def test_the_claim_one_more_bit_doubles_the_endless_loop(step, ratio):
    body = f"if m >= 1 << n:\n            break\n        {step}"
    src = ENDLESS.format(start="0", body=body)
    fn = acl.load(src, "test:endless")
    lines = [acl.line_cost(fn, ([0], n, 1, 1)) for n in (10, 11)]
    assert lines[1] / lines[0] == pytest.approx(ratio, rel=0.15)
    assert is_exponential(bounds(src)["f"].bound) == (ratio > 1)


SUBMASKS = "def f(a, n, mask, k):\n    {setup}\n    while sub:\n        g(sub)\n        {step}\n"
ALL_MASKS = (
    "def f(a, n):\n    full = (1 << n) - 1\n    for mask in {masks}:\n        rest = {rest}\n"
    "        sub = rest\n        while True:\n            g(sub)\n            if not sub:\n"
    "                break\n            sub = (sub - 1) & rest\n"
)
STEP = "sub = (sub - 1) & mask"


@pytest.mark.parametrize(
    "step",
    [STEP, "sub = mask & (sub - 1)", "sub = sub - 1 & mask", "sub = (sub - mask) & mask"],
)
def test_submasks_of_a_mask(step):
    air = bounds(SUBMASKS.format(setup="sub = mask", step=step))["f"]
    assert air.bound == "O(2^n)"
    assert any(SUBMASK_CAVEAT in u for u in air.uncertainties)  # n is the bits set
    assert not any(WHILE_CAVEAT in u for u in air.uncertainties)


def test_submasks_of_a_known_width_need_no_caveat():
    setup = "full = (1 << k) - 1\n    sub = full"
    air = bounds(SUBMASKS.format(setup=setup, step="sub = (sub - 1) & full"))["f"]
    assert air.bound == "O(2^k)"
    assert not any(SUBMASK_CAVEAT in u for u in air.uncertainties)


@pytest.mark.parametrize("rest", ["mask", "full ^ mask", "full & ~mask"])
def test_submasks_of_every_mask_are_three_to_the_n(rest):
    air = bounds(ALL_MASKS.format(masks="range(1 << n)", rest=rest))["f"]
    assert air.bound == "O(3^n)", air
    assert not any(SUBMASK_CAVEAT in u for u in air.uncertainties)


@pytest.mark.parametrize(
    ("setup", "step"),
    [
        ("sub = mask", "sub = sub & (sub - 1)"),  # one step per bit set
        ("sub = mask", "sub &= sub - 1"),
        ("sub = mask", "sub = (sub - 1) & 255"),
        ("sub = mask", "sub = (sub - 1) & mask\n        mask >>= 1"),
        ("sub = mask", "sub = (sub - 1) & mask\n        sub >>= 1"),
        ("sub = mask", "sub = (sub >> 1) & mask"),
        ("mask = len(a) - 1\n    sub = mask", STEP),  # at most n submasks
        ("mask = (1 << 8) - 1\n    sub = mask", STEP),
        ("mask = (1 << n.bit_length()) - 1\n    sub = mask", STEP),
    ],
)
def test_falsification_other_mask_loops_are_not(setup, step):
    src = SUBMASKS.format(setup=setup, step=step)
    if "mask = " in setup:
        src = src.replace("n, mask, k", "n, k")  # a local, not a parameter
    air = bounds(src)["f"]
    assert not is_exponential(air.bound), air


SPLIT_STEPS = [
    ("sub -= 1", "sub &= mask"),
    ("sub = sub - 1", "sub = sub & mask"),
    ("sub -= 1", "sub = mask & sub"),
    ("sub -= 1", "if sub < 0:\n            break\n        sub &= mask"),
    ("sub -= mask", "sub &= mask"),
    ("less = sub - 1", "sub = less & mask"),
    ("less = (sub - mask)", "sub = mask & less"),
    ("sub &= mask", "sub -= 1"),
]
OTHER_SPLITS = [
    ("less = sub - 1", "sub &= less"),  # one step per bit set
    ("sub -= 2", "sub &= mask"),
    ("sub -= k", "sub &= mask"),
    ("sub += 1", "sub &= mask"),
    ("sub -= 1", "sub |= mask"),
    ("sub -= 1", "sub &= 255"),
    ("sub -= 1", "sub &= mask\n        sub >>= 1"),
    ("sub -= 1", "sub &= mask\n        mask >>= 1"),
    ("sub -= 1", "if k:\n            sub &= mask"),  # not on every step
    ("sub -= 1", "for i in a:\n            sub &= mask"),
    ("less = sub - 1", "less >>= 1\n        sub = less & mask"),
    ("less = k - 1", "sub = less & mask"),
    ("k -= 1", "sub &= mask"),
]


@pytest.mark.parametrize(("first", "second"), SPLIT_STEPS)
def test_submask_step_over_two_lines(first, second):
    step = f"{first}\n        {second}"
    air = bounds(SUBMASKS.format(setup="sub = mask", step=step))["f"]
    assert air.bound == "O(2^n)"
    assert any(SUBMASK_CAVEAT in u for u in air.uncertainties)

    pairs = ALL_MASKS.format(masks="{masks}", rest="mask").replace("rest", "mask")
    pairs = pairs.replace("sub = (sub - 1) & mask", step.replace("\n", "\n    "))
    pairs = pairs.replace("def f(a, n)", "def f(a, n, k)")
    assert bounds(pairs.format(masks="range(1 << n)"))["f"].bound == "O(3^n)"
    assert bounds(pairs.format(masks="range(n)"))["f"].bound == "O(n^2)"  # control


@pytest.mark.parametrize(("first", "second"), OTHER_SPLITS)
def test_falsification_other_split_steps_are_not(first, second):
    step = f"{first}\n        {second}"
    air = bounds(SUBMASKS.format(setup="sub = mask", step=step))["f"]
    assert not is_exponential(air.bound), air


@pytest.mark.parametrize(
    ("second", "ratio"), [("sub &= mask", 2.0), ("sub &= sub + 1", 1.0)], ids=["flagged", "control"]
)
def test_the_claim_one_more_bit_doubles_the_split_step(second, ratio):
    # n & (n - 1), written the long way round, clears one bit per step
    step = f"sub -= 1\n        {second}"
    src = SUBMASKS.format(setup="sub = mask", step=step).replace("g(sub)", "a[0]")
    fn = acl.load(src, "test:split")
    lines = [acl.line_cost(fn, ([0], 1, (1 << bits) - 1, 1)) for bits in (10, 11)]
    assert lines[1] / lines[0] == pytest.approx(ratio, rel=0.15)
    assert is_exponential(bounds(src)["f"].bound) == (ratio > 1)


def test_submasks_of_masks_from_an_endless_loop():
    step = "sub = m\n        while sub:\n            sub = (sub - 1) & m\n        m += 1"
    body = f"if m >= 1 << n:\n            break\n        {step}"
    assert bounds(ENDLESS.format(start="0", body=body))["f"].bound == "O(3^n)"


@pytest.mark.parametrize("masks", ["range(len(a))", "range(n)"])
def test_submasks_of_list_indices_stay_quadratic(masks):
    # 3^b for n = 2^b masks is n^1.58
    assert bounds(ALL_MASKS.format(masks=masks, rest="mask"))["f"].bound == "O(n^2)"


def test_submasks_reach_the_caller():
    loop = SUBMASKS.format(setup="sub = mask", step=STEP).replace("while sub:", "while True:")
    src = loop + "def g2(m):\n    return f([], 1, m, 2)\ndef g3(x):\n    return f([], 1, 7, 2)\n"
    found = bounds(src)
    assert found["g2"].bound == "O(2^n)"
    assert degree(found["g3"].bound) == 0  # control: a constant mask

    pairs = ALL_MASKS.format(masks="range(1 << n)", rest="mask")
    assert bounds(pairs + "def g4(size):\n    f([], size)\n")["g4"].bound == "O(3^size)"


@pytest.mark.parametrize(
    ("masks", "bound", "ratio"),
    [("range(1 << n)", "O(3^n)", 3.0), ("range(n)", "O(n^2)", 1.0)],
    ids=["flagged", "control"],
)
def test_the_claim_one_more_bit_triples_the_pairs(masks, bound, ratio):
    src = ALL_MASKS.format(masks=masks, rest="mask").replace("g(sub)", "a[0]")
    fn = acl.load(src, "test:submasks")
    lines = [acl.line_cost(fn, ([0], n)) for n in (8, 9)]
    assert lines[1] / lines[0] == pytest.approx(ratio, rel=0.15)
    assert bounds(src)["f"].bound == bound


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
