"""Work on a part of a loop's variable is the loop's data, walked once.

`for row in rows: for c in row` and `[list(x) for x in args]` are linear in the
total size of the data, not quadratic. Every rule here has a control that must
stay quadratic, because a rule that is too eager would hide real O(n^2) code.
"""

from __future__ import annotations

import pytest

import quadfix.acl as acl
from quadfix.air import CallGraph, _module_functions, ts_parse

LINEAR = {
    "matrix cells": "def f(rows):\n    t = 0\n    for row in rows:\n        for c in row:\n            t += c\n    return t",
    "enumerate": "def f(rows):\n    t = 0\n    for row in rows:\n        for j, c in enumerate(row):\n            t += j * c\n    return t",
    "range(len(v))": "def f(rows):\n    t = 0\n    for row in rows:\n        for j in range(len(row)):\n            t += row[j]\n    return t",
    "dict items": "def f(ds):\n    t = 0\n    for d in ds:\n        for k, v in d.items():\n            t += v\n    return t",
    "attribute": "def f(nodes):\n    t = 0\n    for nd in nodes:\n        for c in nd.children:\n            t += c\n    return t",
    "comprehension clauses": "def f(rows):\n    return [c for row in rows for c in row]",
    "slice of loop var": "def f(lines):\n    return [ln[2:] for ln in lines]",
    "list(loop var)": "def f(args):\n    return [list(x) for x in args]",
    "loop var .copy()": "def f(xs):\n    out = []\n    for x in xs:\n        out.append(x.copy())\n    return out",
}

QUADRATIC = {
    "all pairs": "def f(xs):\n    t = 0\n    for x in xs:\n        for y in xs:\n            t += x * y\n    return t",
    "suffix scan": "def f(xs):\n    t = 0\n    for i in range(len(xs)):\n        for x in xs[i:]:\n            t += x\n    return t",
    "range(i+1, n)": "def f(xs):\n    t = 0\n    for i in range(len(xs)):\n        for j in range(i + 1, len(xs)):\n            t += xs[i] * xs[j]\n    return t",
    # range(i) counts to the VALUE i: a triangular loop, not a part of i's data
    "triangular range(i)": "def f(a):\n    t = 0\n    for i in range(len(a)):\n        for j in range(i):\n            t += a[j]\n    return t",
    "comprehension range(i)": "def f(a):\n    return [a[j] for i in range(len(a)) for j in range(i)]",
    "reversed(range(i))": "def f(a):\n    t = 0\n    for i in range(len(a)):\n        for j in reversed(range(i)):\n            t += a[j]\n    return t",
    "range(len(v), n)": "def f(rows):\n    t = 0\n    for row in rows:\n        for j in range(len(row), len(rows)):\n            t += j\n    return t",
    "range(len(v) - 1)": "def f(rows):\n    t = 0\n    for row in rows:\n        for j in range(len(row) - 1):\n            t += row[j]\n    return t",
    "unknown method": "def f(rows):\n    t = 0\n    for row in rows:\n        for c in row.expand():\n            t += c\n    return t",
    "variable rebound": "def f(rows, big):\n    t = 0\n    for row in rows:\n        row = big\n        for c in row:\n            t += c\n    return t",
    "copy of another sequence": "def f(xs):\n    out = []\n    for x in xs:\n        out.append(list(xs))\n    return out",
    "slice of another sequence": "def f(xs):\n    return [xs[1:] for x in xs]",
    "membership in another list": "def f(xs):\n    seen = []\n    for x in xs:\n        if x in seen:\n            pass\n        seen.append(x)\n    return seen",
}


@pytest.mark.parametrize("name", LINEAR)
def test_work_on_a_part_of_the_loop_variable_is_linear(name):
    air = acl.extract_air(LINEAR[name])
    assert air.bound == "O(n)", air
    assert not air.hidden  # not reported as a hidden cost either
    assert air.evidence  # and the reason is on record
    assert any("total size of nested data" in u for u in air.uncertainties)


@pytest.mark.parametrize("name", QUADRATIC)
def test_controls_stay_quadratic(name):
    air = acl.extract_air(QUADRATIC[name])
    assert air.bound == "O(n^2)", air


def test_a_middle_loop_still_multiplies():
    src = "def f(rows, m):\n    t = 0\n    for row in rows:\n        for k in range(m):\n            for c in row:\n                t += c\n    return t"
    assert acl.extract_air(src).bound == "O(n^2*m)"


def test_rebinding_by_a_nested_for_is_not_the_element():
    src = (
        "def f(rows, big):\n    t = 0\n    for row in rows:\n"
        "        for row in big:\n            pass\n"
        "        for c in row:\n            t += c\n    return t"
    )
    loops = acl.extract_air(src).loops
    assert [loop["amortized"] for loop in loops if loop["line"] == 6] == [False]


def test_rule_does_not_change_plain_quadratic_caveats():
    air = acl.extract_air(QUADRATIC["all pairs"])
    assert not any("total size of nested data" in u for u in air.uncertainties)
    assert not air.evidence


# -- map(f, v) and filter(f, v) walk v once ---------------------------------------

LAZY_LINEAR = {
    "map": "def f(rows): return [list(map(int, r)) for r in rows]",
    "filter": "def f(rows): return [list(filter(None, r)) for r in rows]",
    "map of a part": "def f(rows): return [sum(map(int, r.split())) for r in rows]",
    "map over filter": "def f(rows): return [set(map(int, filter(None, r))) for r in rows]",
    "slice of a mapped list": "def f(rows): return [sum(list(map(int, r))[1:]) for r in rows]",
    "item of a filtered list": "def f(rows): return [sum(list(filter(None, r))[0]) for r in rows]",
    "method of str": "def f(rows): return [list(map(str.strip, r)) for r in rows]",
    "int read elsewhere": (
        "def f(rows, k: int = int(3)):\n    assert isinstance(k, (int, str))\n"
        "    return [list(map(int, r)) for r in rows]"
    ),
    "for loop": "def f(rows):\n    t = 0\n    for r in rows:\n        for x in map(int, r):\n            t += x\n    return t",
    "methods named map": (
        "class Box:\n    def map(self, g):\n        return self.pool.map(g, self.v)\n\n"
        "def f(rows): return [list(map(int, r)) for r in rows]"
    ),
}

LAZY_QUADRATIC = {
    "another sequence": "def f(a): return [list(map(int, a)) for _ in a]",
    "another sequence, filter": "def f(a): return [list(filter(None, a)) for _ in a]",
    "loop variable is the function": "def f(a): return [list(map(g, a)) for g in a]",
    "two iterables": "def f(a): return [list(map(int, r, a)) for r in a]",
    "starred iterables": "def f(a): return [list(map(int, *r)) for r in a]",
    "starred function": "def f(a, fs): return [list(map(*fs, r)) for r in a]",
    # f runs once per item, so its own cost counts: a.index scans all of a
    "map(a.index)": "def f(a): return [list(map(a.index, r)) for r in a]",
    "filter by a scan": "def f(a): return [list(filter(lambda x: x in a, r)) for r in a]",
    "unknown function": "def f(a, g): return [list(map(g, r)) for r in a]",
    # an item of map(g, r) is whatever g returns, here all of a
    "item of a mapped list": "def f(a): return [sum(list(map(lambda _: a, r))[0]) for r in a]",
}

ONE_ROW_EACH = "def f(rows): return [list(map(int, r)) for r in rows]\n"
MAP_REDEFINED = {
    "def": "def map(g, v): return v * 99\n" + ONE_ROW_EACH,
    "def after use": ONE_ROW_EACH + "def map(g, v): return v * 99\n",
    "assignment": "map = pool.map\n" + ONE_ROW_EACH,
    "import": "from pool import map\n" + ONE_ROW_EACH,
    "import as": "from pool import imap as map\n" + ONE_ROW_EACH,
    "class": "class map(list): pass\n" + ONE_ROW_EACH,
    "parameter": ONE_ROW_EACH.replace("(rows)", "(rows, map)"),
    "with target": "with pool() as map: pass\n" + ONE_ROW_EACH,
    "int by def": "def int(x): return x * 99\n" + ONE_ROW_EACH,
    "int by import": "from slow import parse as int\n" + ONE_ROW_EACH,
    "int by unpacking": "int, k = slow, 3\n" + ONE_ROW_EACH,
    "int by parameter": ONE_ROW_EACH.replace("(rows)", "(rows, int=None)"),
    "int by lambda": "g = lambda int: int\n" + ONE_ROW_EACH,
    "int by except": "try: pass\nexcept E as int: pass\n" + ONE_ROW_EACH,
}


def module_air(src: str):
    """The AIR of `f`, read inside its module."""
    graph = CallGraph(ts_parse(src).root_node)
    return graph.air(_module_functions(graph.module)["f"], "f")


@pytest.mark.parametrize("name", LAZY_LINEAR)
def test_regression_map_filter_part_of_loop_var(name):
    air = module_air(LAZY_LINEAR[name])
    assert air.bound == "O(n)", air
    assert not air.hidden


@pytest.mark.parametrize("name", LAZY_QUADRATIC)
def test_map_filter_controls_stay_quadratic(name):
    air = module_air(LAZY_QUADRATIC[name])
    assert air.bound == "O(n^2)", air


@pytest.mark.parametrize("name", MAP_REDEFINED)
def test_redefined_map_is_not_a_part(name):
    air = module_air(MAP_REDEFINED[name])
    assert air.bound == "O(n^2)", air
