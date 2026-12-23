"""`map(f, xs)`, `filter(f, xs)` and `sorted(xs, key=f)` cost what the comprehension costs.

Dogfooding: `list(map(tri, range(n)))` was O(1) where `[tri(k) for k in range(n)]` is
O(n^2). The reference of each case is its comprehension, whose own rules are tested in
test_call_graph.py; the expected bound is written out so both sides can fail.
"""

from __future__ import annotations

import time

import pytest

import quadfix.air as air
from quadfix.air import CallGraph, ts_parse
from quadfix.targets import discover_functions

HELPERS = (
    "NAMES = ['a']\n"
    "def tri(k):\n    s = 0\n    for i in range(k):\n        s += i\n    return s\n"
    "def total(row):\n    s = 0\n    for x in row:\n        s += x\n    return s\n"
    "def cnt(x, ys):\n    c = 0\n    for y in ys:\n        c += x == y\n    return c\n"
    "def rest(a, i):\n    for j in range(i + 1, len(a)):\n        h(a[j])\n"
    "def named(x):\n    return [n for n in NAMES if n == x]\n"
    "def mid(k):\n    return tri(k)\n"
    "@cache\ndef kept(k):\n    return tri(k)\n"
)
SEEN = (
    "    def seen(x):\n        for y in ys:\n            if x == y:\n                return True\n"
)

# name -> (body with map/filter, body with the comprehension, bound)
PAIRS = {
    "counter": ("list(map(tri, range(n)))", "[tri(k) for k in range(n)]", "O(n^2)"),
    "counter over a length": (
        "list(map(tri, range(len(xs))))",
        "[tri(k) for k in range(len(xs))]",
        "O(n^2)",
    ),
    "through a second function": ("sum(map(mid, range(n)))", "sum([mid(k) for k in range(n)])", "O(n^2)"),
    "repeated list": ("list(map(cnt, xs, repeat(ys)))", "[cnt(x, ys) for x in xs]", "O(n^2)"),
    "repeated list first": (
        "list(map(rest, itertools.repeat(xs), range(len(xs))))",
        "[rest(xs, i) for i in range(len(xs))]",
        "O(n^2)",
    ),
    "in a for loop": (
        "[list(map(cnt, xs, repeat(ys))) for _ in ys]",
        "[[cnt(x, ys) for x in xs] for _ in ys]",
        "O(n^3)",
    ),
    "rows": ("list(map(total, xs))", "[total(x) for x in xs]", "O(n)"),
    "rows of rows": (
        "[map(total, x) for x in xs]",
        "[[total(r) for r in x] for x in xs]",
        "O(n)",
    ),
    "numbers from a list": ("list(map(tri, xs))", "[tri(x) for x in xs]", "O(n)"),
    "module constant": ("list(map(named, xs))", "[named(x) for x in xs]", "O(n)"),
    "cached helper": ("list(map(kept, range(n)))", "[kept(k) for k in range(n)]", "O(n)"),
}  # fmt: skip

# the same for a lambda, a scanning method and `key=`: the second dogfooding
ITEM_PAIRS = {
    "key helper": ("max(range(n), key=tri)", "max([tri(k) for k in range(n)])", "O(n^2)"),
    "key lambda, helper": ("sorted(xs, key=lambda x: cnt(x, ys))", "[cnt(x, ys) for x in xs]", "O(n^2)"),
    "key lambda, counter": ("min(range(n), key=lambda k: tri(k))", "[tri(k) for k in range(n)]", "O(n^2)"),
    "key lambda, scan": ("sorted(xs, key=lambda x: ys.index(x))", "[ys.index(x) for x in xs]", "O(n^2)"),
    "key lambda, loop": (
        "sorted(xs, key=lambda x: [y for y in ys if y < x])",
        "[[y for y in ys if y < x] for x in xs]",
        "O(n^2)",
    ),
    "key method": ("sorted(xs, key=ys.index)", "[ys.index(x) for x in xs]", "O(n^2)"),
    "sort key": ("xs.sort(key=lambda x: ys.count(x))", "[ys.count(x) for x in xs]", "O(n^2)"),
    "map lambda": ("list(map(lambda x: cnt(x, ys), xs))", "[cnt(x, ys) for x in xs]", "O(n^2)"),
    "map method": ("list(map(ys.index, xs))", "[ys.index(x) for x in xs]", "O(n^2)"),
    "filter lambda": ("list(filter(lambda x: ys.count(x) > 1, xs))", "[x for x in xs if ys.count(x) > 1]", "O(n^2)"),
    "map lambda, repeated list": (
        "list(map(lambda x, b: sum(b), xs, repeat(ys)))",
        "[sum(ys) for x in xs]",
        "O(n^2)",
    ),
    "in a for loop": (
        "[sorted(xs, key=lambda x: ys.index(x)) for _ in ys]",
        "[[ys.index(x) for x in xs] for _ in ys]",
        "O(n^3)",
    ),
    "lambda in a lambda": (
        "sorted(xs, key=lambda x: min(ys, key=lambda y: zs.index(y)))",
        "[[zs.index(y) for y in ys] for x in xs]",
        "O(n^3)",
    ),
    "cheap key": ("sorted(xs, key=lambda x: x[1])", "[x[1] for x in xs]", "O(n)"),
    "key walks the row": ("sorted(xs, key=lambda r: sum(r))", "[sum(r) for r in xs]", "O(n)"),
    "key loops over the row": (
        "sorted(xs, key=lambda r: sum(v * v for v in r))",
        "[sum(v * v for v in r) for r in xs]",
        "O(n)",
    ),
    "key helper walks the row": ("sorted(xs, key=lambda r: total(r))", "[total(r) for r in xs]", "O(n)"),
}  # fmt: skip


def airs(src: str) -> dict:
    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    return {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}


def bound(body: str, setup: str = "") -> str:
    return airs(f"{HELPERS}def f(xs, ys, n):\n{setup}    return {body}\n")["f"].bound


@pytest.mark.parametrize("name", PAIRS)
def test_regression_mapped_call_costs_its_comprehension(name):
    mapped, comprehension, want = PAIRS[name]
    assert bound(comprehension) == want  # control
    assert bound(mapped) == want


@pytest.mark.parametrize("name", ITEM_PAIRS)
def test_regression_item_function_costs_its_comprehension(name):
    called, comprehension, want = ITEM_PAIRS[name]
    assert bound(comprehension) == want  # control
    assert bound(called) == want


def test_lambda_cost_reaches_the_caller():
    src = "def g(xs, o):\n    return sorted(xs, key=lambda x: o.index(x))\n"
    src += "def f(rows, o):\n    return [g(o, o) for _ in rows]\n"
    assert airs(src)["f"].bound == "O(n^3)"


def test_constant_range_does_not_size_the_helper():
    assert bound("list(map(tri, range(9)))") == "O(n)"


def test_filter_over_a_closure():
    assert bound("[x for x in xs if seen(x)]", SEEN) == "O(n^2)"  # control
    assert bound("list(filter(seen, xs))", SEEN) == "O(n^2)"


def test_mapped_cost_reaches_the_caller():
    src = HELPERS + "def g(m):\n    return list(map(tri, range(m)))\ndef f(n):\n    return g(n)\n"
    assert airs(src)["f"].bound == "O(n^2)"


def test_hint_and_caveat_name_the_helper():
    found = airs(HELPERS + "def f(xs, ys):\n    return list(map(cnt, xs, repeat(ys)))\n")["f"]
    assert any("`cnt`" in h and "once per item" in h for h in found.hints)
    assert any("the cost of `cnt`" in u for u in found.uncertainties)


UNCOUNTED = {
    "builtin": "list(map(str, xs))",
    "cheap method": "list(map(xs.append, ys))",
    "builtin key": "sorted(xs, key=len)",
    "no key": "sorted(xs)",
    "key of another function": "h(xs, key=lambda x: ys.index(x))",
    "a lambda that is not called per item": "h(lambda x: ys.index(x))",
    "key over written arguments": "max(xs, ys, key=lambda x: ys.index(x))",
    "starred key": "max(*xs, key=lambda x: ys.index(x))",
    "no iterable": "map(tri)",
    "None": "list(filter(None, xs))",
    "method named map": "pool.map(tri, range(n))",
    "only repeats": "map(tri, repeat(n))",
    "starred": "list(map(cnt, *xs))",
}


@pytest.mark.parametrize("name", UNCOUNTED)
def test_other_maps_add_no_loop(name):
    """Falsification: only a module function mapped over a known iterable counts."""
    assert bound(UNCOUNTED[name]) == "O(1)"


def test_shadowed_names_add_no_loop():
    shadow = "def map(g, x):\n    return x\n"
    assert (
        airs(HELPERS + shadow + "def f(n):\n    return map(tri, range(n))\n")["f"].bound == "O(1)"
    )
    assert airs(HELPERS + "def f(n, tri):\n    return map(tri, range(n))\n")["f"].bound == "O(1)"


def test_falsification_without_mappers_the_cost_is_lost(monkeypatch):
    monkeypatch.setattr(air, "MAPPERS", ())
    assert bound(PAIRS["counter"][0]) == "O(1)"


def test_adversarial_deeply_nested_lambdas_finish():
    body = "x0"
    for i in range(60):
        body = f"min(xs, key=lambda x{i}: {body})"
    assert bound(body).startswith("O(n^")


def test_adversarial_many_and_nested_maps_finish():
    chain = "xs"
    for _ in range(40):
        chain = f"map(total, {chain})"
    lines = "".join(f"    list(map(tri, range(n + {i})))\n" for i in range(2_000))
    start = time.perf_counter()
    assert airs(f"{HELPERS}def f(xs, n):\n{lines}    return list({chain})\n")["f"].bound == "O(n^2)"
    assert time.perf_counter() - start < 10
