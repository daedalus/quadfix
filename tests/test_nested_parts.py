"""Work on a part of a loop's variable is the loop's data, walked once.

`for row in rows: for c in row` and `[list(x) for x in args]` are linear in the
total size of the data, not quadratic. Every rule here has a control that must
stay quadratic, because a rule that is too eager would hide real O(n^2) code.
"""

from __future__ import annotations

import pytest

import quadfix.acl as acl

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
