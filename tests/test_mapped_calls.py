"""`map(helper, xs)` and `filter(helper, xs)` cost what the comprehension costs.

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
    "attribute": "list(map(xs.index, ys))",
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


def test_adversarial_many_and_nested_maps_finish():
    chain = "xs"
    for _ in range(40):
        chain = f"map(total, {chain})"
    lines = "".join(f"    list(map(tri, range(n + {i})))\n" for i in range(2_000))
    start = time.perf_counter()
    assert airs(f"{HELPERS}def f(xs, n):\n{lines}    return list({chain})\n")["f"].bound == "O(n^2)"
    assert time.perf_counter() - start < 10
