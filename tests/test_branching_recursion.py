"""Static bounds AIR used to miss: a recursion that calls itself more than once per
level (exponential, was O(1)), and scans in a `while` condition or of a parameter."""

from __future__ import annotations

import argparse
import time

import pytest

import quadfix.acl as acl
from quadfix.air import BRANCH_CAVEAT, PARAM_SCAN_CAVEAT, CallGraph, ts_parse
from quadfix.growth import degree, is_exponential
from quadfix.targets import discover_functions


def airs(src: str) -> dict:
    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    return {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}


def says(air, caveat: str) -> bool:
    return any(caveat in u for u in air.uncertainties)


BRANCHING = {
    "fibonacci": "def f(n):\n    return n if n < 2 else f(n - 1) + f(n - 2)",
    "take or skip": (
        "def f(a, i, left):\n    if i == len(a):\n        return left == 0\n"
        "    return f(a, i + 1, left) or f(a, i + 1, left - a[i])"
    ),
    "skip, then maybe take": (
        "def f(a, i, last):\n    if i == len(a):\n        return 0\n    best = f(a, i + 1, last)\n"
        "    s, e = a[i]\n    if s >= last:\n        best = max(best, 1 + f(a, i + 1, e))\n    return best"
    ),
    "hanoi": "def f(n, a, b, c):\n    if n:\n        f(n - 1, a, c, b)\n        f(n - 1, c, b, a)",
    "shrink from either end": (
        "def f(s, i, j):\n    if i >= j:\n        return 0\n    if s[i] == s[j]:\n"
        "        return 2 + f(s, i + 1, j - 1)\n    return max(f(s, i + 1, j), f(s, i, j - 1))"
    ),
    "in a loop": (
        "def f(coins, amount):\n    if not amount:\n        return 0\n    best = 99\n"
        "    for c in coins:\n        if c <= amount:\n"
        "            best = min(best, 1 + f(coins, amount - c))\n    return best"
    ),
    "in a comprehension": "def f(n):\n    return sum(f(n - k) for k in (1, 2)) if n > 0 else 1",
    "from the loop variable on": (
        "def f(a, start, last):\n    t = 1\n    for j in range(start, len(a)):\n"
        "        if a[j] % last == 0:\n            t += f(a, j + 1, a[j])\n    return t"
    ),
    "backtracking": (
        "def f(adj, i, used):\n    if i == len(adj):\n        return 1\n    t = f(adj, i + 1, used)\n"
        "    for r in adj[i]:\n        if r not in used:\n            used.add(r)\n"
        "            t += f(adj, i + 1, used)\n            used.remove(r)\n    return t"
    ),
    "step through a name": "def f(n):\n    if n < 1:\n        return 1\n    k = n - 1\n    return f(k) + f(k)",
    "keyword arguments": "def f(a, i=0):\n    return f(a, i=i + 1) + f(a, i=i + 2) if i < len(a) else 1",
}  # fmt: skip

NOT_BRANCHING = {
    "one call": "def f(n):\n    return f(n - 1) if n else 0",
    "either branch": "def f(a, i, t):\n    if a[i]:\n        return f(a, i + 1, t)\n    return f(a, i + 1, t + 1)",
    "if and else": "def f(n):\n    if n % 2:\n        x = f(n - 1)\n    else:\n        x = f(n - 2)\n    return x",
    "elif": "def f(n):\n    if n > 9:\n        n = f(n - 3)\n    elif n > 1:\n        n = f(n - 1)\n    return n",
    "ternary": "def f(n):\n    return (f(n - 1) if n % 2 else f(n - 2)) if n > 1 else 0",
    "match": (
        "def f(n):\n    match n % 2:\n        case 0:\n            x = f(n - 1)\n"
        "        case _:\n            x = f(n - 2)\n    return x"
    ),
    "loop left at once": "def f(a, i):\n    for x in a:\n        if x:\n            return f(a, i + 1)\n    return 0",
    "halving": "def f(n):\n    return f(n // 2) + f(n // 2) if n else 0",
    "merge sort": "def f(a, lo, hi):\n    m = (lo + hi) // 2\n    if lo < hi:\n        f(a, lo, m)\n        f(a, m + 1, hi)",
    "quicksort": "def f(a, lo, hi):\n    if lo < hi:\n        p = part(a, lo, hi)\n        f(a, lo, p - 1)\n        f(a, p + 1, hi)",
    "segment tree": "def f(t, i):\n    return t[i] + f(t, 2 * i + 1) + f(t, 2 * i + 2) if i < len(t) else 0",
    "tree with a depth": "def f(t, d):\n    return max(f(t.left, d + 1), f(t.right, d + 1)) if t else d",
    "tuple tree with a depth": "def f(t, d):\n    if not t:\n        return d\n    l, r = t\n    return max(f(l, d + 1), f(r, d + 1))",
    "children with a depth": "def f(t, d):\n    for c in t.children:\n        f(c, d + 1)",
    "paths with a depth": "def f(p, d):\n    for name in listdir(p):\n        f(join(p, name), d + 1)",
    "graph with a depth": "def f(adj, u, d, seen):\n    for v in adj[u]:\n        if v not in seen:\n            f(adj, v, d + 1, seen)",
    "dict memo": "def f(n, memo):\n    if n not in memo:\n        memo[n] = f(n - 1, memo) + f(n - 2, memo)\n    return memo[n]",
    "table memo": "def f(t, i, j):\n    if t[i][j] is None:\n        t[i][j] = f(t, i - 1, j) + f(t, i, j - 1)\n    return t[i][j]",
    "cached": "@cache\ndef f(n):\n    return f(n - 1) + f(n - 2) if n > 1 else n",
    "visited set": "def f(i, j, seen):\n    if (i, j) in seen:\n        return\n    seen.add((i, j))\n    f(i + 1, j, seen)\n    f(i, j + 1, seen)",
    "string built from names": "def f(names, path):\n    for name in names[path]:\n        f(names, path + '.' + name)",
    "parser cursor": (
        "def f(s, i):\n    while i < len(s):\n        if s[i] == '[':\n            i = f(s, i + 1)\n"
        "        elif s[i] == ']':\n            return i + 1\n        else:\n            i += 1\n    return i"
    ),
    "flood fill": "def f(g, i, j):\n    if mark(g, i, j):\n        f(g, i + 1, j)\n        f(g, i - 1, j)\n        f(g, i, j + 1)\n        f(g, i, j - 1)",
}  # fmt: skip


@pytest.mark.parametrize("name", BRANCHING)
def test_branching_recursion_is_superlinear(name):
    air = airs(BRANCHING[name])["f"]
    assert degree(air.bound) >= 2, air
    assert says(air, BRANCH_CAVEAT)
    assert any("calls itself" in h for h in air.hints)


@pytest.mark.parametrize("name", NOT_BRANCHING)
def test_falsification_other_recursions_stay_silent(name):
    air = airs(NOT_BRANCHING[name])["f"]
    assert not says(air, BRANCH_CAVEAT), air
    assert degree(air.bound) < 2


def test_nested_helper_reaches_the_function_that_calls_it():
    src = (
        "def f(a):\n    def rec(i):\n        if i >= len(a):\n            return 0\n"
        "        return max(rec(i + 1), a[i] + rec(i + 2))\n    return rec(0)\n"
    )
    found = airs(src)
    assert degree(found["f"].bound) >= 2
    assert found["f"].inherited == "rec"  # one finding, in rec

    # control: a constant argument is constant work
    fib = BRANCHING["fibonacci"] + "\ndef g(x):\n    return x + f(10)\n"
    assert degree(airs(fib)["g"].bound) == 0


@pytest.mark.parametrize(
    ("src", "ratio"),
    [
        ("def f(a, i=0):\n    return f(a, i + 1) + f(a, i + 1) if i < len(a) else 1", 2.0),
        ("def f(a, i=0):\n    return f(a, i + 1) if i < len(a) else 1", 1.0),
    ],
    ids=["flagged", "control"],
)
def test_the_claim_one_more_item_doubles_the_calls(src, ratio):
    fn = acl.load(src, "test:branching")
    lines = [acl.line_cost(fn, ([0] * n,)) for n in (12, 13)]
    assert lines[1] / lines[0] == pytest.approx(ratio, rel=0.15)
    assert says(airs(src)["f"], BRANCH_CAVEAT) == (ratio > 1)


def test_adversarial_many_self_calls_finish():
    # exclusive branches: no pair is an early hit
    body = "".join(f"    if n == {i}:\n        return f(n - 1)\n" for i in range(3000))
    start = time.perf_counter()
    assert not says(airs(f"def f(n):\n{body}    return 0\n")["f"], BRANCH_CAVEAT)
    assert time.perf_counter() - start < 10


# what a call hands on: the parameter whole, plus one item
CARRIED = {
    "set union": "used | {r}",
    "set union, item first": "{r} | used",
    "longer union": "(used | {r} | extra)",
    "symmetric difference": "used ^ {r}",
    "union method": "used.union({r})",
    "set display": "{*used, r}",
    "dict display": "{**used, r: 1}",
    "list display": "[*used, r]",
    "list, item first": "[r] + used",
    "bitmask": "used | (1 << r)",
}

CARRYING = (
    "def f(i, used, adj, extra):\n    if i == len(adj):\n        return 0\n"
    "    top = f(i + 1, used, adj, extra)\n    r = adj[i]\n"
    "    return max(top, 1 + f(i + 1, {carried}, adj, extra))\n"
)


@pytest.mark.parametrize("name", CARRIED)
def test_regression_carried_set_hides_branching(name):
    # control: the same recursion with the parameter passed on as it came
    control = airs(CARRYING.format(carried="used"))["f"]
    assert is_exponential(control.bound), control

    air = airs(CARRYING.format(carried=CARRIED[name]))["f"]
    assert is_exponential(air.bound), air
    assert says(air, BRANCH_CAVEAT)


@pytest.mark.parametrize(
    "src",
    [
        # one call per level
        "def f(i, used, adj):\n    return f(i + 1, used | {adj[i]}, adj) if i < len(adj) else used",
        # a tree walk that carries its path
        "def f(t, path, d):\n    if t:\n        f(t.l, path | {t.v}, d + 1)\n        f(t.r, path | {t.v}, d + 1)",
        # a heap-shaped tree: `2 * i | 1` replaces i, it does not keep it
        "def f(t, i, d):\n    if i < len(t):\n        f(t, i << 1, d + 1)\n        f(t, i << 1 | 1, d + 1)",
        # a part of the parameter
        "def f(s, d):\n    if s:\n        f(s & 1, d + 1)\n        f(s & 2, d + 1)",
    ],
    ids=["one call", "tree", "heap", "part"],
)  # fmt: skip
def test_falsification_carried_set_without_branching(src):
    air = airs(src)["f"]
    assert not says(air, BRANCH_CAVEAT), air
    assert not is_exponential(air.bound)


def test_adversarial_union_function_is_not_a_method():
    # `union(...)` has no object to read: unknown result, no crash
    src = CARRYING.format(carried="union(used, r)")
    assert not says(airs(src)["f"], BRANCH_CAVEAT)


def test_adversarial_long_union_finishes():
    union = " | ".join(["{r}"] * 3000 + ["used"])
    start = time.perf_counter()
    assert is_exponential(airs(CARRYING.format(carried=union))["f"].bound)
    assert time.perf_counter() - start < 10


# -- scans ---------------------------------------------------------------------
@pytest.mark.parametrize(
    "src",
    [
        "def f(a):\n    a = list(a)\n    k = 0\n    while k in a:\n        k += 1\n    return k",
        "def f(a):\n    k = len(a)\n    while sum(a) > k:\n        k += 1\n    return k",
        "def f(s):\n    t = 0\n    for c in s:\n        t += s.rindex(c)\n    return t",
        "def f(s):\n    t = 0\n    for c in s:\n        t += s.rfind(c)\n    return t",
    ],
)
def test_regression_scan_on_every_iteration(src):
    assert degree(airs(src)["f"].bound) == 2


@pytest.mark.parametrize(
    "src",
    [
        "def f(a):\n    a = set(a)\n    k = 0\n    while k in a:\n        k += 1\n    return k",
        "def f(a):\n    i = 0\n    while i < len(a):\n        i += 1\n    return i",
        # a start position: the scans share one pass
        "def f(s):\n    i = len(s)\n    while i > 0:\n        i = s.rfind('x', 0, i)\n    return i",
    ],
)
def test_falsification_cheap_conditions_stay_linear(src):
    assert degree(airs(src)["f"].bound) <= 1


MEMBER = "def f(xs, ys):\n    return [x for x in xs if x in ys]\n"


def test_search_of_an_untyped_parameter_is_a_caveat():
    air = airs(MEMBER)["f"]
    assert air.bound == "O(n)"  # most callers pass a set
    assert says(air, PARAM_SCAN_CAVEAT)

    outside = "def f(x, ys):\n    return x in ys\n"
    assert not says(airs(outside)["f"], PARAM_SCAN_CAVEAT)
    for kind, bound in (("set", "O(n)"), ("list", "O(n^2)")):
        typed = airs(MEMBER.replace("ys)", f"ys: {kind})"))["f"]
        assert typed.bound == bound
        assert not says(typed, PARAM_SCAN_CAVEAT)


def test_run_times_the_search_of_an_untyped_parameter():
    src = "def f(xs, ys):\n    t = 7\n    for x in xs:\n        t += (x in ys) + 1\n    return t\n"
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=300_000,
    )
    dyn = acl.analyze_program("t.py", src, opts)["functions"][0]["dynamic"]
    assert degree(dyn["growth"]["label"]) == 1  # invisible to line counts
    assert degree(dyn["timing"]["label"]) == 2
