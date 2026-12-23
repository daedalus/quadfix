"""Static bounds for ints that outgrow a machine word: each step costs the digits so far,
which AIR read as O(1)."""

from __future__ import annotations

import time

import pytest

from quadfix.air import (
    ENUMERATION_CAVEAT,
    INT_FACTOR_CAVEAT,
    INT_GROWTH_WHY,
    INT_QUOTIENT_WHY,
    INT_TOWER_CAVEAT,
    INT_TOWER_WHY,
    extract_air,
)
from quadfix.growth import degree, is_exponential


def bound_and_whys(src: str):
    air = extract_air(src)
    return air, {h["why"] for h in air.hidden}


GROWING = {
    "factorial": "def f(n):\n    r = 1\n    for i in range(2, n + 1):\n        r *= i\n    return r",
    "written out": "def f(n):\n    r = 1\n    for i in range(n):\n        r = r * (i + 1)\n    return r",
    "falling": "def f(n, k):\n    r = 1\n    for i in range(k):\n        r *= n - i\n    return r",
    "counting while": (
        "def f(n):\n    r = 1\n    i = 2\n    while i < n:\n        r *= i\n        i += 1\n"
        "    return r"
    ),
    "digits": "def f(a):\n    r = 0\n    for d in a:\n        r = r * 10 + d\n    return r",
    "digits, other order": "def f(a):\n    r = 0\n    for d in a:\n        r = d + 256 * r\n    return r",
    "bytes": "def f(a):\n    r = 0\n    for b in a:\n        r = (r << 8) | b\n    return r",
    "shifts": "def f(x, p):\n    for _ in range(p):\n        x = (x << 3) + (x << 1)\n    return x",
}  # fmt: skip

BOUNDED = {
    "reduced": "def f(a, m):\n    r = 0\n    for d in a:\n        r = (r * 10 + d) % m\n    return r",
    "reduced after": "def f(a, m):\n    r = 0\n    for d in a:\n        r = r * 31 + d\n        r %= m\n    return r",
    "masked after": "def f(a):\n    r = 0\n    for d in a:\n        r = r * 31 + d\n        r &= 65535\n    return r",
    "divided": "def f(n, k):\n    r = 1\n    for i in range(k):\n        r *= n - i\n        r //= i + 1\n    return r",
    "restarted": (
        "def f(a):\n    out = []\n    r = 0\n    for d in a:\n        if d < 0:\n"
        "            out.append(r)\n            r = 0\n        else:\n            r = r * 10 + d\n    return out"
    ),
    "float start": "def f(n):\n    r = 1.0\n    for i in range(1, n):\n        r *= i\n    return r",
    "float factor": "def f(n):\n    r = 1\n    for i in range(1, n):\n        r *= i / n\n    return r",
    "factor of unknown type": "def f(a, p):\n    r = 1\n    for x in a:\n        r *= p\n    return r",
    "polynomial": "def f(a, x):\n    r = 0\n    for c in a:\n        r = r * x + c\n    return r",
    "back-off": "def f(tries):\n    d = 1\n    for i in range(tries):\n        wait(d)\n        d *= 2\n    return d",
    "fixed count": "def f(a):\n    r = 1\n    for i in range(1, 20):\n        r *= i\n    return r",
    "fixed slice": "def f(a):\n    r = 0\n    for b in a[:4]:\n        r = (r << 8) | b\n    return r",
    "tested size": "def f(n):\n    b = 1\n    while b < n:\n        b <<= 1\n    return b",
    "list repeated": "def f(n):\n    r = []\n    for i in range(n):\n        r = r * i\n    return r",
    "outside a loop": "def f(x, k):\n    x = (x << 3) + (x << 1)\n    return x",
}  # fmt: skip


@pytest.mark.parametrize("name", GROWING)
def test_growing_int_costs_its_digits(name):
    air, whys = bound_and_whys(GROWING[name])
    assert degree(air.bound) == 2, air
    assert whys == {INT_GROWTH_WHY}
    assert any("combine halves" in h for h in air.hints)


@pytest.mark.parametrize("name", BOUNDED)
def test_falsification_bounded_ints_stay_linear(name):
    air, whys = bound_and_whys(BOUNDED[name])
    assert INT_GROWTH_WHY not in whys, air
    assert degree(air.bound) <= 1


@pytest.mark.parametrize(
    "body",
    [
        "factorial(n) // factorial(r) // factorial(n - r)",
        "math.factorial(n) // (math.factorial(r) * math.factorial(n - r))",
        "factorial(n) / factorial(n - r)",
    ],
)
def test_quotient_of_factorials_is_superlinear(body):
    air, whys = bound_and_whys(f"def f(n, r):\n    return {body}\n")
    assert air.bound == "O(n^2)"
    assert whys == {INT_QUOTIENT_WHY}
    assert any("math.comb" in h for h in air.hints)


@pytest.mark.parametrize(
    "body", ["factorial(n)", "factorial(n) // r", "factorial(9) // factorial(4)", "comb(n, r)"]
)
def test_falsification_other_factorials(body):
    air, whys = bound_and_whys(f"def f(n, r):\n    return {body}\n")
    assert not whys
    assert degree(air.bound) == 0


def test_own_factorial_is_not_a_big_int_builtin():
    src = "def factorial(n):\n    return table[n]\n\ndef f(n, r):\n    return factorial(n) // factorial(r)"
    from quadfix.air import CallGraph, ts_parse
    from quadfix.targets import discover_functions

    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    airs = {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}
    assert degree(airs["f"].bound) == 0


TOWER = "def f(a, k):\n    t = a\n    for _ in range(k):\n        t = {step}\n    return t"


@pytest.mark.parametrize("step", ["a ** t", "2 ** t", "(a + 1) ** (t)"])
def test_power_tower_is_a_lower_bound(step):
    air, whys = bound_and_whys(TOWER.format(step=step))
    assert is_exponential(air.bound), air
    assert whys == {INT_TOWER_WHY}
    assert any(INT_TOWER_CAVEAT in u and ENUMERATION_CAVEAT in u for u in air.uncertainties)
    assert any("pow(a, e, m)" in h for h in air.hints)


@pytest.mark.parametrize(
    "step", ["a ** t % m", "pow(a, t, m)", "t ** 0.5", "a ** (t % 7)", "a ** 2", "1.5 ** t"]
)
def test_falsification_other_powers_are_no_tower(step):
    air, whys = bound_and_whys(TOWER.format(step=step))
    assert INT_TOWER_WHY not in whys, air
    assert not any(INT_TOWER_CAVEAT in u for u in air.uncertainties)


def test_polynomial_growth_has_no_tower_caveat():
    air, _whys = bound_and_whys(GROWING["factorial"])
    assert not any(INT_TOWER_CAVEAT in u for u in air.uncertainties)


def test_adversarial_tower_rebuilt_in_a_loop():
    # a fixed height is constant work per item, however large the constant
    src = "def f(a):\n    for x in a:\n        t = x\n        for _ in range(3):\n            t = x ** t\n"
    assert INT_TOWER_WHY not in bound_and_whys(src)[1]


def test_the_claim_each_step_has_as_many_digits_as_the_last_value():
    tower = [2]
    for _ in range(4):  # 2, 4, 16, 65536, 2 ** 65536
        tower.append(2 ** tower[-1])
    assert [t.bit_length() - 1 for t in tower[1:]] == tower[:-1]


LIST_PRODUCTS = {
    "elements": "def f(a):\n    r = 1\n    for x in a:\n        r *= x\n    return r",
    "written out": "def f(a):\n    r = 1\n    for x in a:\n        r = x * r\n    return r",
    "by index": "def f(a):\n    r = 1\n    for i in range(len(a)):\n        r *= a[i]\n    return r",
    "enumerate": "def f(a):\n    r = 1\n    for i, x in enumerate(a):\n        r *= x\n    return r",
    "zip": "def f(a, b):\n    r = 1\n    for x, y in zip(a, b):\n        r *= x * y\n    return r",
    "read as ints": "def f(a):\n    r = 1\n    for x in a:\n        r *= int(x)\n    return r",
    "annotated": "def f(a: list[int]) -> int:\n    r = 1\n    for x in a:\n        r *= x\n    return r",
    "math.prod": "def f(a):\n    return math.prod(a)",
    "reduce": "def f(a):\n    return functools.reduce(operator.mul, a, 1)",
    "prod of a generator": "def f(a):\n    return math.prod(x + 1 for x in a)",
    "reduce with a lambda": "def f(a):\n    return reduce(lambda x, y: x * y, a)",
}  # fmt: skip

OTHER_PRODUCTS = {
    "annotated floats": "def f(a: list[float]):\n    r = 1\n    for x in a:\n        r *= x\n    return r",
    "read as floats": "def f(a):\n    r = 1\n    for x in a:\n        r *= float(x)\n    return r",
    "float start": "def f(a):\n    r = 1.0\n    for x in a:\n        r *= x\n    return r",
    "reduced": "def f(a, m):\n    r = 1\n    for x in a:\n        r = r * x % m\n    return r",
    "attribute": "def f(a):\n    r = 1\n    for x in a:\n        r *= x.scale\n    return r",
    "array shape": "def f(arr):\n    r = 1\n    for d in arr.shape:\n        r *= d\n    return r",
    "prod of a shape": "def f(arr):\n    return math.prod(arr.shape)",
    "prod of floats": "def f(a: list[float]):\n    return math.prod(a)",
    "prod of a literal": "def f(x, y):\n    return math.prod((x, y))",
    "prod of counts": "def f(a):\n    return math.prod(len(x) for x in a)",
    "prod of quotients": "def f(a, m):\n    return math.prod(x / m for x in a)",
    "numpy prod": "def f(a):\n    return np.prod(a)",
    "reduce with +": "def f(a):\n    return reduce(lambda x, y: x + y, a)",
}  # fmt: skip


@pytest.mark.parametrize("name", LIST_PRODUCTS)
def test_product_of_a_list_costs_its_digits(name):
    air, whys = bound_and_whys(LIST_PRODUCTS[name])
    assert degree(air.bound) == 2, air
    assert whys == {INT_GROWTH_WHY}
    assert any(INT_FACTOR_CAVEAT in u for u in air.uncertainties)  # floats would be linear


@pytest.mark.parametrize("name", OTHER_PRODUCTS)
def test_falsification_other_products_stay_linear(name):
    air, whys = bound_and_whys(OTHER_PRODUCTS[name])
    assert INT_GROWTH_WHY not in whys, air
    assert degree(air.bound) <= 1
    assert not any(INT_FACTOR_CAVEAT in u for u in air.uncertainties)


def test_product_inside_a_loop_is_cubic():
    src = "def f(a):\n    return [math.prod(a[: i + 1]) for i in range(len(a))]\n"
    assert degree(bound_and_whys(src)[0].bound) == 3


def _digit_work(step, start: int, n: int) -> int:
    """Bits read by n steps, from the values themselves."""
    total, value = 0, start
    for i in range(1, n + 1):
        total += value.bit_length()
        value = step(value, i)
    return total


@pytest.mark.parametrize(
    ("step", "ratio"),
    [
        (lambda r, i: r * 10 + 7, 4),
        (lambda r, i: (r << 3) + (r << 1), 4),
        (lambda r, i: r * (i % 50 + 2), 4),  # a product of small ints
        (lambda r, i: (r * 10 + 7) % 1009, 2),  # control: reduced, so linear
    ],
    ids=["digits", "shifts", "product", "reduced"],
)
def test_the_claim_digits_read(step, ratio):
    assert _digit_work(step, 1, 2000) / _digit_work(step, 1, 1000) == pytest.approx(ratio, rel=0.1)


def test_adversarial_many_updates_finish():
    body = "".join(f"        r{i} = r{i} * 10 + d\n        r{i} %= 7\n" for i in range(2000))
    start = time.perf_counter()
    air, whys = bound_and_whys(f"def f(a):\n    for d in a:\n{body}")
    assert not whys and degree(air.bound) == 1
    assert time.perf_counter() - start < 10
