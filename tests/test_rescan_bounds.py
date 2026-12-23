"""Static bounds for three shapes AIR read as O(1) or O(n): a result asked for twice per
level, a scanned-off rest passed on as a slice, and a sort whose index walks back."""

from __future__ import annotations

import time

import pytest

import quadfix.acl as acl
from quadfix.air import BRANCH_CAVEAT, REPEAT_CAVEAT, REST_COPY_WHY, CallGraph, ts_parse
from quadfix.growth import degree
from quadfix.targets import discover_functions


def airs(src: str) -> dict:
    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    return {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}


def says(air, caveat: str) -> bool:
    return any(caveat in u for u in air.uncertainties)


REPEATED = {
    "tree depth": (
        "def f(t):\n    if t is None:\n        return 0\n    if f(t.left) > f(t.right):\n"
        "        return 1 + f(t.left)\n    return 1 + f(t.right)"
    ),
    "heap order": (
        "def f(t, i):\n    if i >= len(t):\n        return 0\n"
        "    if f(t, 2 * i + 1) is None or f(t, 2 * i + 2) is None:\n        return None\n"
        "    return f(t, 2 * i + 1) + f(t, 2 * i + 2)"
    ),
    "each child twice": (
        "def f(t):\n    n = 0\n    for c in t.children:\n        if f(c) > 1:\n"
        "            n += f(c)\n    return n"
    ),
}

NOT_REPEATED = {
    "each child once": "def f(t):\n    return 1 + max(f(t.left), f(t.right)) if t else 0",
    "kept in a name": "def f(t):\n    x, y = f(t.left), f(t.right)\n    return x if x > y else y",
    "one half twice": "def f(b, n):\n    return f(b, n // 2) * f(b, n // 2) if n else 1",
    "token stream": (
        "def f(toks):\n    x = f(toks)\n    if toks.pop() == '+':\n        x += f(toks)\n    return x"
    ),
    "search tree": (
        "def f(t, k):\n    if k < t.key:\n        return f(t.left, k)\n"
        "    if k > t.key:\n        return f(t.right, k)\n    return t"
    ),
    "name bound again": (
        "def f(t):\n    c = t.a\n    f(c)\n    c = t.b\n    f(c)\n    f(t.d)\n"
    ),
    "memo": (
        "def f(t, memo):\n    if t not in memo:\n        memo[t] = f(t.l, memo) + f(t.r, memo)"
        " + f(t.l, memo)\n    return memo[t]"
    ),
}  # fmt: skip


@pytest.mark.parametrize("name", REPEATED)
def test_result_asked_for_twice_is_superlinear(name):
    air = airs(REPEATED[name])["f"]
    assert degree(air.bound) >= 2, air
    assert says(air, REPEAT_CAVEAT)
    assert any("keep it in a variable" in h for h in air.hints)


@pytest.mark.parametrize("name", NOT_REPEATED)
def test_falsification_each_result_once(name):
    air = airs(NOT_REPEATED[name])["f"]
    assert not says(air, REPEAT_CAVEAT), air
    assert degree(air.bound) < 2


@pytest.mark.parametrize(
    "src",
    [
        # precedence climbing: the second call reads on where the first stopped
        "def f(toks, p):\n    x = f(toks, p + 1)\n    while toks:\n"
        "        toks.pop()\n        x += f(toks, p + 1)\n    return x",
        "def g(toks):\n    pos = 0\n    def f(p):\n        nonlocal pos\n        x = f(p + 1)\n"
        "        while toks[pos] == p:\n            pos += 1\n            x += f(p + 1)\n"
        "        return x\n    return f(0)",
        "def f(it, p):\n    return next(it) + f(it, p + 1) + f(it, p + 1)",
    ],
    ids=["pop", "nonlocal position", "next"],
)
def test_regression_token_stream_is_not_branching(src):
    found = airs(src)
    assert not any(says(a, BRANCH_CAVEAT) or says(a, REPEAT_CAVEAT) for a in found.values())


def test_backtracking_on_one_list_still_branches():
    # control: append and pop undo each other, nothing is consumed
    src = (
        "def f(a, i, path):\n    if i == len(a):\n        return 1\n    path.append(a[i])\n"
        "    t = f(a, i + 1, path)\n    path.pop()\n    return t + f(a, i + 1, path)"
    )
    assert says(airs(src)["f"], BRANCH_CAVEAT)


# -- the rest after a scan -------------------------------------------------------
SCANNED_REST = {
    "find": "def f(s):\n    i = s.find(',')\n    return [s] if i < 0 else [s[:i]] + f(s[i + 1:])",
    "index moved by a while": (
        "def f(s):\n    if not s:\n        return 0\n    i = 0\n    while i < len(s) and s[i] == s[0]:\n"
        "        i += 1\n    return 1 + f(s[i:])"
    ),
    "from a found position": (
        "def f(s):\n    p = s.find('[')\n    if p < 0:\n        return s\n    j = p + 1\n"
        "    while s[j] != ']':\n        j += 1\n    return s[:p] + f(s[j + 1:])"
    ),
}  # fmt: skip

OTHER_REST = {
    "merge sort": "def f(a):\n    m = len(a) // 2\n    return merge(f(a[:m]), f(a[m:])) if m else a",
    "shifted middle": "def f(a):\n    m = len(a) >> 1\n    return f(a[m:]) if m else a",
    "a piece of unknown size": "def f(a, k):\n    return f(a[k:], k) if len(a) > k else a",
    "size read from a call": "def f(b):\n    n = size(b)\n    return f(b[n:]) if n else b",
    "not passed on": "def f(s):\n    i = s.find(',')\n    t = s[i:]\n    return f(i) if t else 0",
}  # fmt: skip


@pytest.mark.parametrize("name", SCANNED_REST)
def test_scanned_off_rest_is_copied_per_level(name):
    air = airs(SCANNED_REST[name])["f"]
    assert degree(air.bound) == 2, air
    assert any(h["why"] == REST_COPY_WHY for h in air.hidden)


@pytest.mark.parametrize("name", OTHER_REST)
def test_falsification_other_rests_stay_silent(name):
    air = airs(OTHER_REST[name])["f"]
    assert not any(h["why"] == REST_COPY_WHY for h in air.hidden), air
    assert degree(air.bound) < 2


# -- an index that walks back ----------------------------------------------------
GNOME = (
    "def f(a):\n    i = 0\n    while i < len(a):\n        if i == 0 or a[i - 1] <= a[i]:\n"
    "            i += 1\n        else:\n            a[i - 1], a[i] = a[i], a[i - 1]\n"
    "            {back}\n    return a"
)

ONE_WAY = {
    "push back": (
        "def f(s):\n    i = n = 0\n    while i < len(s):\n        i += 1\n"
        "        if s[i - 1] == '-':\n            i -= 1\n            n += skip(s)\n    return n"
    ),
    "three-way partition": (
        "def f(a):\n    lo = mid = 0\n    hi = len(a) - 1\n    while mid <= hi:\n"
        "        if a[mid] == 0:\n            a[lo], a[mid] = a[mid], a[lo]\n            lo += 1\n"
        "            mid += 1\n        elif a[mid] == 1:\n            mid += 1\n        else:\n"
        "            a[mid], a[hi] = a[hi], a[mid]\n            hi -= 1\n    return a"
    ),
    "reverse": (
        "def f(a):\n    i, j = 0, len(a) - 1\n    while i < j:\n"
        "        a[i], a[j] = a[j], a[i]\n        i += 1\n        j -= 1\n    return a"
    ),
    "sift up": (
        "def f(a, i):\n    while i > 0:\n        p = (i - 1) // 2\n"
        "        a[p], a[i] = a[i], a[p]\n        i = p\n    return a"
    ),
}


@pytest.mark.parametrize("back", ["i -= 1", "i = i - 1", "i = max(i - 1, 0)"])
def test_index_that_walks_back_is_quadratic(back):
    air = airs(GNOME.format(back=back))["f"]
    assert air.bound == "O(n^2)"
    assert any("walks back" in h for h in air.hints)


@pytest.mark.parametrize("name", ONE_WAY)
def test_falsification_other_indices_stay_linear(name):
    assert degree(airs(ONE_WAY[name])["f"].bound) <= 1


# -- the claims, in counted lines ------------------------------------------------
def heap(n):
    return ([0] * n, 0)


@pytest.mark.parametrize(
    ("src", "args", "sizes"),
    [
        (REPEATED["heap order"], heap, (31, 63)),
        (GNOME.format(back="i -= 1"), lambda n: (list(range(n, 0, -1)),), (50, 100)),
    ],
    ids=["repeated", "gnome"],
)
def test_the_claim_twice_the_size_costs_four_times(src, args, sizes):
    # control: the same shape without the repeat doubles only
    linear = NOT_REPEATED["each child once"].replace("t.left", "t[:len(t) // 2]")
    linear = linear.replace("t.right", "t[len(t) // 2 + 1:]")
    cost = [acl.line_cost(acl.load(linear, "test:l"), ([0] * n,)) for n in (31, 63)]
    assert cost[1] / cost[0] == pytest.approx(2, rel=0.15)

    fn = acl.load(src, "test:rescan")
    cost = [acl.line_cost(fn, args(n)) for n in sizes]
    assert cost[1] / cost[0] > 3.4


def test_adversarial_many_calls_and_steps_finish():
    calls = "".join(f"    f(t.c{i})\n" for i in range(2000))
    steps = "".join(f"        i += {i + 1}\n        i -= {i + 1}\n" for i in range(2000))
    start = time.perf_counter()
    assert not says(airs(f"def f(t):\n{calls}")["f"], REPEAT_CAVEAT)
    assert degree(airs(f"def f(a):\n    i = 0\n    while i < 9:\n{steps}")["f"].bound) <= 1
    assert time.perf_counter() - start < 10
