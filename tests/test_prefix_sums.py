"""Mechanical rewrite `sum(a[:i])` in a loop -> prefix sums, on functions that
match no specification: what it rewrites, what it refuses, and that values
outside the guard keep the original's behaviour."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.mechanical import PREFIX_SUMS, SET_MIN, mechanical_edits

IMPORT = "from itertools import accumulate\n"


def edits_of(src):
    fn = acl.ts_function(acl.ts_parse(src))
    return [e for e in mechanical_edits(fn) if e.pattern == PREFIX_SUMS]


def apply_edits(src, es):
    data = src.encode()
    for e in sorted(es, key=lambda e: -e.start):
        data = data[: e.start] + e.text.encode() + data[e.end :]
    return data.decode()


def compiled(src):
    scope = {}
    exec(IMPORT + src, scope)
    return scope["f"]


def rewritten(src):
    assert edits_of(src), src
    return compiled(apply_edits(src, edits_of(src)))


def outcome(fn, *args):
    try:
        return "ok", repr(fn(*args))
    except Exception as exc:  # the raised type is the outcome
        return "raise", type(exc).__name__


def total(a, lo, hi):
    """The sum of a[lo:hi] by its definition, for 0 <= lo and hi <= len(a)."""
    acc = 0
    for i, x in enumerate(a):
        if lo <= i < hi:
            acc += x
    return acc


def pairs(n):
    return [(i, j) for i in range(n) for j in range(n)]


COMP = "def f(a):\n    return [{e} for {loops}]\n"
# (expression, loops, the value by definition)
REWRITES = {
    "prefix": ("sum(a[:i])", "i in range(len(a))", lambda a, n: [total(a, 0, i) for i in range(n)]),
    "prefix with item": (
        "sum(a[: i + 1])",
        "i, x in enumerate(a)",
        lambda a, n: [total(a, 0, i + 1) for i in range(n)],
    ),
    "suffix": ("sum(a[i:])", "i in range(len(a))", lambda a, n: [total(a, i, n) for i in range(n)]),
    "suffix after": (
        "sum(a[1 + i :])",
        "i in range(len(a))",
        lambda a, n: [total(a, i + 1, n) for i in range(n)],
    ),
    "whole prefix": (
        "sum(a[:i])",
        "i in range(len(a) + 1)",
        lambda a, n: [total(a, 0, i) for i in range(n + 1)],
    ),
    "from one": (
        "sum(a[: i - 1])",
        "i in range(1, len(a))",
        lambda a, n: [total(a, 0, i - 1) for i in range(1, n)],
    ),
    "backwards": (
        "sum(a[i:])",
        "i in range(len(a) - 1, -1, -1)",
        lambda a, n: [total(a, i, n) for i in reversed(range(n))],
    ),
    "subarray": (
        "sum(a[i : j + 1])",
        "i in range(len(a)) for j in range(i, len(a))",
        lambda a, n: [total(a, i, j + 1) for i, j in pairs(n) if j >= i],
    ),
    "maybe empty subarray": (
        "sum(a[i:j])",
        "i in range(len(a)) for j in range(len(a))",
        lambda a, n: [total(a, i, j) for i, j in pairs(n)],
    ),
    "in an expression": (
        "sum(a[:i]) * 2 - a[i]",
        "i in range(len(a))",
        lambda a, n: [total(a, 0, i) * 2 - a[i] for i in range(n)],
    ),
}
INTS = [
    [],
    [1],
    [0] * SET_MIN,
    [True] * SET_MIN,
    [(-3) ** i for i in range(SET_MIN + 1)],
    list(range(SET_MIN - 1)),
    [10**30, -1] * SET_MIN,
]


@pytest.mark.parametrize("name", REWRITES)
def test_ints_match_the_definition(name):
    e, loops, oracle = REWRITES[name]
    src = COMP.format(e=e, loops=loops)
    old, new = compiled(src), rewritten(src)
    for a in INTS:
        assert old(a) == oracle(a, len(a))  # control
        assert repr(new(a)) == repr(old(a))  # repr: True is not 1


@pytest.mark.parametrize("name", REWRITES)
def test_adversarial_values_outside_the_guard(name):
    e, loops, _oracle = REWRITES[name]
    src = COMP.format(e=e, loops=loops)
    old, new = compiled(src), rewritten(src)
    n = 2 * SET_MIN
    others = [
        [0.1] * n,  # a running float sum rounds differently
        [1e100, 1.0, -1e100] * n,
        [float("nan"), 1] * n,
        ["a"] * n,
        [[1]] * n,
        [*range(n), 0.5],
        tuple(range(n)),
        "ab" * n,
        None,
        7,
    ]
    for a in others:
        assert outcome(old, a) == outcome(old, a)  # control
        assert outcome(new, a) == outcome(old, a), a


def test_falsification_unguarded_floats_are_caught():
    # decoy: prefix sums with no guard. sum() compensates float rounding from
    # Python 3.12 on, and `p[-1] - p[i]` cancels on every version
    src = COMP.format(e="sum(a[i:])", loops="i in range(len(a))")
    decoy = (
        "def f(a):\n    p = [0, *accumulate(a)]\n    return [p[-1] - p[i] for i in range(len(a))]\n"
    )
    a = [1e100, 1.0] * SET_MIN
    assert outcome(compiled(decoy), a) != outcome(compiled(src), a)
    assert outcome(rewritten(src), a) == outcome(compiled(src), a)


def test_loop_with_length_in_a_local():
    src = (
        "def f(a):\n    n = len(a)\n    best = 0\n    for i in range(n):\n"
        "        for j in range(i + 1, n + 1):\n            best = best + sum(a[i:j]) % 7\n"
        "    return best\n"
    )
    old, new = compiled(src), rewritten(src)
    for a in INTS:
        want = sum(total(a, i, j) % 7 for i, j in pairs(len(a) + 1) if j > i)
        assert old(a) == want  # control
        assert new(a) == want


LOOP = "def f(a, b, k=20):\n    n = 0\n"
REFUSED = {
    "index may be negative": "    for i in range(len(a)):\n        n = n + sum(a[: i - 1])\n",
    "index may pass the end": "    for i in range(len(a) + 1):\n        n = n + sum(a[: i + 1])\n",
    "index of another list": "    for i in range(len(b)):\n        n = n + sum(a[:i])\n",
    "enumerate from an offset": "    for i, x in enumerate(a, 1):\n        n = n + sum(a[:i])\n",
    "index is an item": "    for i in a:\n        n = n + sum(a[:i])\n",
    "index is a parameter": "    for i in range(len(a)):\n        n = n + sum(a[:b])\n",
    "index rebound": "    for i in range(len(a)):\n        i += 1\n        n = n + sum(a[:i])\n",
    "index bound twice": (
        "    for i in range(len(a)):\n        n = n + sum(a[:i])\n    for i in b:\n        pass\n"
    ),
    "named ends a fixed width apart": (
        "    for i in range(1, len(a)):\n        lo = i - 1\n        hi = i + 1\n"
        "        n = n + sum(a[lo:hi])\n"
    ),
    "named end that may be negative": (
        "    for i in range(len(a)):\n        lo = i - b\n        n = n + sum(a[lo:i])\n"
    ),
    "named end bound to something else too": (
        "    for i in range(len(a)):\n        lo = max(0, i - b)\n        n = n + sum(a[lo:i])\n"
        "        lo = b\n        lo = len(b)\n"
    ),
    "window with an early exit": (
        "    for i in range(len(a) - b + 1):\n        if sum(a[i : i + b]) > 9:\n            return i\n"
    ),
    "window ahead of the start": (
        "    for i in range(len(a)):\n        n = n + sum(a[i - b : i])\n"
    ),
    "window of another list": (
        "    for i in range(len(b)):\n        for k in range(1, len(b) - i):\n"
        "            n = n + sum(a[i : i + k])\n"
    ),
    "window width rebound": (
        "    for i in range(len(a) - b + 1):\n        b += 1\n        n = n + sum(a[i : i + b])\n"
    ),
    "widths of two divisors": (
        "    for i in range(b, len(a) - b):\n        n = n + sum(a[i - b // 2 : i + b - b // 3])\n"
    ),
    "mixed widths that cancel": (
        "    for i in range(b, len(a) - b):\n        n = n + sum(a[i + b // 2 : i + b - b // 2])\n"
    ),
    "mixed widths ahead of the start": (
        "    for i in range(len(a)):\n        n = n + sum(a[i - b // 2 : i - b // 2 + b])\n"
    ),
    # b - b // 2 is one more than b // 2 for an odd b
    "ahead of the start for an odd width": (
        "    for i in range(b // 2, len(a)):\n        n = n + sum(a[i - b + b // 2 : i + b])\n"
    ),
    "half width rebound": (
        "    half = b // 2\n    for i in range(len(a) - half):\n"
        "        n = n + sum(a[i : i + half])\n        half = i\n"
    ),
    "half of a rebound width": (
        "    for i in range(len(a)):\n        b += 1\n        n = n + sum(a[i : i + b // 2])\n"
    ),
    "half by a parameter": (
        "    for i in range(len(a)):\n        n = n + sum(a[i : i + b // k])\n"
    ),
    "divided by minus two": (
        "    for i in range(len(a)):\n        n = n + sum(a[i : i + b // -2])\n"
    ),
    "clamped fixed window": (
        "    for i in range(len(a)):\n        n = n + sum(a[max(0, i - 2) : i + 1])\n"
    ),
    "max with a key": (
        "    for i in range(len(a)):\n        n = n + sum(a[max(0, i - b, key=abs) : i])\n"
    ),
    # range(w, n) is empty at w = n: i is still n - 1 there, and i - w is -1
    "index left over from an earlier step": (
        "    for w in range(1, len(a) + 1):\n        for i in range(w, len(a)):\n"
        "            n = n + 1\n        n = n + sum(a[i - w : i])\n"
    ),
    "width left over from an earlier loop": (
        "    for k in range(1, len(a) + 1):\n        n = n + 1\n"
        "    for i in range(len(a) - k + 1):\n        n = n + sum(a[i : i + k + 1])\n"
    ),
    "loop shortened by another list": (
        "    for i in range(k, len(b)):\n        for j in range(len(a)):\n"
        "            n = n + sum(a[len(a) - k : j])\n"
    ),
    "slice with a step": "    for i in range(len(a)):\n        n = n + sum(a[:i:2])\n",
    "fixed window": "    for i in range(1, len(a)):\n        n = n + sum(a[i - 1 : i + 1])\n",
    "fixed prefix": "    for i in range(len(a)):\n        n = n + sum(a[:3])\n",
    "whole list": "    for i in range(len(a)):\n        n = n + sum(a[:])\n",
    "sum with a start": "    for i in range(len(a)):\n        n = n + sum(a[:i], 1)\n",
    "list mutated": "    for i in range(len(a)):\n        a[i] = sum(a[:i])\n",
    "alias mutated": "    for i in range(len(a)):\n        b[i] = sum(a[:i])\n",
    "early exit": "    for i in range(len(a)):\n        if sum(a[:i]) > 9:\n            return i\n",
    "behind a condition": "    for i in range(len(a)):\n        if i > 9:\n            n = sum(a[:i])\n",
    "no loop": "    n = sum(a[:1])\n",
    "name taken": "    _a_sums = 0\n    for i in range(len(a)):\n        n = n + sum(a[:i])\n",
    "accumulate rebound": (
        "    accumulate = 0\n    for i in range(len(a)):\n        n = n + sum(a[:i])\n"
    ),
}


def test_refusal_control_rewrites():
    assert edits_of(LOOP + "    for i in range(len(a)):\n        n = n + sum(a[:i])\n")


@pytest.mark.parametrize("name", REFUSED)
def test_refuses(name):
    assert edits_of(LOOP + REFUSED[name]) == []


# (slice, loop over i, start and end of the window at i by definition)
WINDOWS = {
    "inside": ("i : i + k", "range(len(a) - k + 1)", lambda i, k: (i, i + k)),
    "inside, one short": ("i : i + k", "range(len(a) - k)", lambda i, k: (i, i + k)),
    "cut at the end": ("i : i + k", "range(len(a))", lambda i, k: (i, i + k)),
    "cut by hand": ("i : min(i + k, len(a))", "range(len(a))", lambda i, k: (i, i + k)),
    "trailing": ("i - k : i", "range(k, len(a))", lambda i, k: (i - k, i)),
    "trailing with item": (
        "i - k + 1 : i + 1",
        "range(k - 1, len(a))",
        lambda i, k: (i - k + 1, i + 1),
    ),
    "trailing, cut": (
        "max(0, i - k + 1) : i + 1",
        "range(len(a))",
        lambda i, k: (i - k + 1, i + 1),
    ),
    "trailing, nested offset": (
        "max(0, i - (k - 1)) : i + 1",
        "range(len(a))",
        lambda i, k: (i - k + 1, i + 1),
    ),
    "centered": ("i - k : i + k + 1", "range(k, len(a) - k)", lambda i, k: (i - k, i + k + 1)),
    "centered, cut": (
        "max(0, i - k) : min(len(a), i + k + 1)",
        "range(len(a))",
        lambda i, k: (i - k, i + k + 1),
    ),
    "backwards": ("i : i + k", "range(len(a) - k, -1, -1)", lambda i, k: (i, i + k)),
    "half width": (
        "i - k // 2 : i + k // 2 + 1",
        "range(k // 2, len(a) - k // 2)",
        lambda i, k: (i - k // 2, i + k // 2 + 1),
    ),
    "half width, cut": (
        "max(0, i - k // 2) : i + (k//2) + 1",
        "range(len(a))",
        lambda i, k: (i - k // 2, i + k // 2 + 1),
    ),
    "rounded half": (
        "i : i + (1 + k) // 2",
        "range(len(a) - (k + 1) // 2 + 1)",
        lambda i, k: (i, i + (k + 1) // 2),
    ),
    "mixed": (
        "i - k // 2 : i - k // 2 + k",
        "range(k // 2, len(a) - k + k // 2 + 1)",
        lambda i, k: (i - k // 2, i - k // 2 + k),
    ),
    "mixed, cut": (
        "max(0, i - k // 2) : i - k // 2 + k",
        "range(len(a))",
        lambda i, k: (i - k // 2, i - k // 2 + k),
    ),
    # past the end by one, for an odd k only
    "mixed, cut for odd widths": (
        "i - k // 2 : i - k // 2 + k",
        "range(k // 2, len(a) - k // 2 + 1)",
        lambda i, k: (i - k // 2, i - k // 2 + k),
    ),
    "half and rounded half": (
        "i - k // 2 : i + (k + 1) // 2",
        "range(k // 2, len(a) - (k + 1) // 2 + 1)",
        lambda i, k: (i - k // 2, i + (k + 1) // 2),
    ),
    "half and whole": (
        "i - (k >> 1) : i + k",
        "range(k, len(a) - k)",
        lambda i, k: (i - k // 2, i + k),
    ),
    "thirds": (
        "max(0, i - k // 3) : i + k - k // 3",
        "range(len(a))",
        lambda i, k: (i - k // 3, i + k - k // 3),
    ),
    "shifted half": (
        "max(0, i - (k >> 1)) : i",
        "range(len(a))",
        lambda i, k: (i - k // 2, i),
    ),
}
WINDOW = "def f(a, k):\n    return [sum(a[{window}]) for i in {loop}]\n"
WIDTHS = [*range(-3, 4), SET_MIN - 1, SET_MIN, SET_MIN + 1, 2 * SET_MIN, 3 * SET_MIN, 99]


@pytest.mark.parametrize("name", WINDOWS)
def test_windows_match_the_definition(name):
    window, loop, ends = WINDOWS[name]
    src = WINDOW.format(window=window, loop=loop)
    old, new = compiled(src), rewritten(src)
    long = [(-3) ** (i % 9) + i for i in range(3 * SET_MIN + 5)]
    fast = 0
    for a in [*INTS, long]:
        for k in WIDTHS:
            if k >= SET_MIN:
                steps = eval(loop, {"a": a, "k": k})
                want = [total(a, *ends(i, k)) for i in steps]
                assert old(a, k) == want  # control
                fast += len(want)
            assert outcome(new, a, k) == outcome(old, a, k), (len(a), k)
    assert fast


@pytest.mark.parametrize("name", WINDOWS)
def test_adversarial_windows_outside_the_guard(name):
    window, loop, _ends = WINDOWS[name]
    src = WINDOW.format(window=window, loop=loop)
    old, new = compiled(src), rewritten(src)
    n = 4 * SET_MIN
    ints = list(range(n))
    cases = [(ints, k) for k in (16.0, float("nan"), None, "16", True, [16], 10**30, -40)]
    cases += [([0.1] * n, SET_MIN), ([1e100, 1.0] * n, SET_MIN), (tuple(ints), SET_MIN)]
    for a, k in cases:
        assert outcome(old, a, k) == outcome(old, a, k)  # control
        assert outcome(new, a, k) == outcome(old, a, k), k


ALL_WIDTHS = {
    "width outside": (
        "for k in range(1, len(a) + 1) for i in range(len(a) - k + 1)",
        lambda n: [(i, k) for k in range(1, n + 1) for i in range(n - k + 1)],
    ),
    "start outside": (
        "for i in range(len(a)) for k in range(1, len(a) - i + 1)",
        lambda n: [(i, k) for i in range(n) for k in range(1, n - i + 1)],
    ),
}


@pytest.mark.parametrize("name", ALL_WIDTHS)
def test_windows_of_all_widths(name):
    loops, windows = ALL_WIDTHS[name]
    src = f"def f(a):\n    return [sum(a[i : i + k]) for {loops[4:]}]\n"
    old, new = compiled(src), rewritten(src)
    assert "min(" not in apply_edits(src, edits_of(src))  # they end inside the list
    for a in INTS:
        want = [total(a, i, i + k) for i, k in windows(len(a))]
        assert old(a) == want  # control
        assert repr(new(a)) == repr(old(a))


def test_window_guard_states_what_it_needs():
    inside, cut = (
        apply_edits(src, edits_of(src))
        for src in (
            WINDOW.format(window="i : i + k", loop=loop)
            for loop in ("range(len(a) - k + 1)", "range(len(a))")
        )
    )
    # few steps do not repay the sums; a full-length loop always does
    assert f"{SET_MIN} <= k <= len(a) - {SET_MIN}" in inside
    assert f"{SET_MIN} <= k and" in cut


def test_half_width_in_a_local():
    src = (
        "def f(a, k):\n    half = k // 2\n    out = []\n    for i in range(half, len(a) - half):\n"
        "        out.append(sum(a[i - half : i + half + 1]))\n    return out\n"
    )
    old, new = compiled(src), rewritten(src)
    # `2 * k // 2` would be k
    assert f"2 * (k // 2) <= len(a) - {SET_MIN}" in apply_edits(src, edits_of(src))
    a = list(range(5 * SET_MIN))
    for k in WIDTHS:
        half = k // 2
        want = [total(a, i - half, i + half + 1) for i in range(half, len(a) - half)]
        if half >= 0:
            assert old(a, k) == want  # control
        assert outcome(new, a, k) == outcome(old, a, k), k


def test_mixed_width_in_a_local():
    src = (
        "def f(a, k):\n    half = k // 2\n"
        "    return [sum(a[max(0, i - half) : i - half + k]) for i in range(len(a))]\n"
    )
    old, new = compiled(src), rewritten(src)
    a = list(range(5 * SET_MIN))
    for k in WIDTHS:
        if k >= 2 * SET_MIN:
            want = [total(a, i - k // 2, i - k // 2 + k) for i in range(len(a))]
            assert old(a, k) == want  # control
        assert outcome(new, a, k) == outcome(old, a, k), k


NAMED = "def f(a, k):\n    out = []\n    n = len(a)\n    for i in {loop}:\n{body}    return out\n"
APPEND = "        out.append(sum(a[lo:hi]))\n"
# (loop, body, ends of the window at i by definition)
NAMED_WINDOWS = {
    "cut by hand": (
        "range(n)",
        "        lo = max(0, i - k)\n        hi = min(n, i + k + 1)\n" + APPEND,
        lambda i, k: (i - k, i + k + 1),
    ),
    "one statement": (
        "range(n)",
        "        lo, hi = max(0, i - k), min(n, i + k + 1)\n" + APPEND,
        lambda i, k: (i - k, i + k + 1),
    ),
    "cut by the slice": (
        "range(n)",
        "        hi = i + k\n        out.append(sum(a[i:hi]))\n",
        lambda i, k: (i, i + k),
    ),
    "end from the start": (
        "range(n - k + 1)",
        "        lo = i\n        hi = lo + k\n" + APPEND,
        lambda i, k: (i, i + k),
    ),
    "half width": (
        "range(n)",
        "        half = k // 2\n        lo = max(0, i - half)\n        hi = i - half + k\n"
        + APPEND,
        lambda i, k: (i - k // 2, i - k // 2 + k),
    ),
    "below a condition": (
        "range(n)",
        "        lo = max(0, i - k)\n        if sum(a[lo:i]) > -(10**9):\n"
        "            out.append(sum(a[lo:i]))\n",
        lambda i, k: (i - k, i),
    ),
}


@pytest.mark.parametrize("name", NAMED_WINDOWS)
def test_windows_with_named_ends(name):
    loop, body, ends = NAMED_WINDOWS[name]
    src = NAMED.format(loop=loop, body=body)
    old, new = compiled(src), rewritten(src)
    long = [(-3) ** (i % 9) + i for i in range(5 * SET_MIN)]
    for a in [*INTS, long, [0.1] * len(long)]:
        for k in [*WIDTHS, 16.0, None]:
            if type(k) is int and k >= SET_MIN and a is long:
                steps = eval(loop, {"n": len(a), "k": k})
                assert old(a, k) == [total(a, *ends(i, k)) for i in steps]  # control
            assert outcome(new, a, k) == outcome(old, a, k), (len(a), k)


def test_named_end_in_a_loop_over_widths():
    src = (
        "def f(a):\n    n = len(a)\n    out = []\n    for k in range(1, n + 1):\n"
        "        for i in range(n - k + 1):\n            j = i + k\n"
        "            out.append(sum(a[i:j]))\n    return out\n"
    )
    old, new = compiled(src), rewritten(src)
    for a in INTS:
        n = len(a)
        want = [total(a, i, i + k) for k in range(1, n + 1) for i in range(n - k + 1)]
        assert old(a) == want  # control
        assert new(a) == want


# ends that lag a step behind the loop
STALE = {
    "both after the sum": "    lo = 0\n    hi = 0\n"
    "    for i in range(n - 1, -1, -1):\n"
    + APPEND
    + "        lo = max(0, i - k)\n        hi = i\n",
    "start after the sum": "    lo = 0\n    for i in range(n - 1, -1, -1):\n        hi = i\n"
    + APPEND
    + "        lo = max(0, i - k)\n",
    "start under a condition": "    lo = 0\n    for i in range(n - 1, -1, -1):\n        hi = i\n"
    "        if i % 7 == 6:\n            lo = max(0, i - k)\n" + APPEND,
}


@pytest.mark.parametrize("name", STALE)
def test_adversarial_stale_ends(name):
    src = f"def f(a, k):\n    out = []\n    n = len(a)\n{STALE[name]}    return out\n"
    old, new = compiled(src), rewritten(src)
    a = list(range(1, 5 * SET_MIN))
    for k in WIDTHS:
        assert outcome(new, a, k) == outcome(old, a, k), k


def test_falsification_stale_ends_taken_as_current(monkeypatch):
    # decoy: any single assignment counts, wherever it stands
    import quadfix.mechanical as mechanical

    # the inner loop is empty at w = n: lo is still 1, and lo + w is n + 1
    src = (
        "def f(a):\n    n = len(a)\n    out = []\n    for w in range(1, n + 1):\n"
        "        for j in range(1, n - w + 1):\n            lo = j\n"
        "        out.append(sum(a[lo : lo + w]))\n    return out\n"
    )
    a = list(range(1, 2 * SET_MIN))
    assert edits_of(src) == []
    monkeypatch.setattr(
        mechanical._MembershipScan, "_just_bound", lambda self, node: self._only_value(node)
    )
    assert outcome(rewritten(src), a) != outcome(compiled(src), a)


def test_falsification_odd_widths_unchecked(monkeypatch):
    # decoy: bounds proven for even k only
    import quadfix.mechanical as mechanical

    window, loop, _ends = WINDOWS["mixed, cut for odd widths"]
    src = WINDOW.format(window=window, loop=loop)
    a, k = list(range(6 * SET_MIN)), 2 * SET_MIN + 1
    assert outcome(rewritten(src), a, k) == outcome(compiled(src), a, k)
    remainders = mechanical._remainders
    monkeypatch.setattr(mechanical, "_remainders", lambda *args: remainders(*args)[:1])
    assert outcome(rewritten(src), a, k) != outcome(compiled(src), a, k)


def test_falsification_unclamped_window_is_caught():
    # decoy: `s[i + k]` with no min(): IndexError where the slice is cut short
    src = WINDOW.format(window="i : i + k", loop="range(len(a))")
    decoy = (
        "def f(a, k):\n    s = [0, *accumulate(a)]\n"
        "    return [s[i + k] - s[i] for i in range(len(a))]\n"
    )
    a = list(range(2 * SET_MIN))
    assert outcome(compiled(decoy), a, SET_MIN) != outcome(compiled(src), a, SET_MIN)
    assert outcome(rewritten(src), a, SET_MIN) == outcome(compiled(src), a, SET_MIN)


def test_reaches_a_fixed_point():
    for e, loops, _oracle in REWRITES.values():
        src = COMP.format(e=e, loops=loops)
        assert edits_of(apply_edits(src, edits_of(src))) == []


def test_long_chains_do_not_recurse():
    # one offset of thousands of terms, and thousands of names for one index
    offset = COMP.format(e="sum(a[: i" + " + 1 - 1" * 3000 + "])", loops="i in range(len(a))")
    names = "".join(f"        v{i + 1} = v{i}\n" for i in range(3000))
    chain = f"def f(a):\n    for v0 in range(len(a)):\n{names}        x = sum(a[:v3000])\n"
    assert edits_of(offset)
    edits_of(chain)  # rewriting it is optional, crashing is not


def test_beside_a_membership_rewrite():
    # both insert a line before the same loop
    src = (
        "def f(a):\n    out = []\n    for i, x in enumerate(a):\n"
        "        out.append((x * 2 in a, sum(a[:i])))\n    return out\n"
    )
    es = mechanical_edits(acl.ts_function(acl.ts_parse(src)))
    assert {e.pattern for e in es} == {"list_membership", PREFIX_SUMS}
    new = compiled(apply_edits(src, es))
    for a in INTS:
        assert new(a) == [(any(2 * x == y for y in a), total(a, 0, i)) for i, x in enumerate(a)]


def run(tmp_path, src, **kw):
    opts = dict(
        function=["f"],
        run=True,
        rewrite=str(tmp_path / "out.py"),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000, 2000],
        budget=1_000_000,
        sarif=None,
    )
    opts = argparse.Namespace(**{**opts, **kw})
    return acl.analyze_program(str(tmp_path / "t.py"), src, opts)


MIXED = COMP.format(e="sum(a[:i]) * 2 - a[i]", loops="i in range(len(a))")


def test_end_to_end_applies_and_imports(tmp_path):
    report = run(tmp_path, MIXED)
    (row,) = report["functions"][0]["dynamic"]["mechanical"]
    assert (row["pattern"], row["rewrite"]) == (PREFIX_SUMS, "queued")
    assert all(r["verified"] and r["applied"] for r in report["rewrites"])
    out = (tmp_path / "out.py").read_text()
    assert out.count(IMPORT) == 1
    scope = {}
    exec(out, scope)
    a = INTS[4]
    assert scope["f"](a) == [2 * total(a, 0, i) - x for i, x in enumerate(a)]


def test_end_to_end_window(tmp_path):
    # `* 2 - a[i]`: no specification matches
    src = "def f(a, k):\n    return [sum(a[i : i + k]) * 2 - a[i] for i in range(len(a) - k + 1)]\n"
    report = run(tmp_path, src)
    (row,) = report["functions"][0]["dynamic"]["mechanical"]
    assert (row["pattern"], row["rewrite"]) == (PREFIX_SUMS, "queued")
    assert all(r["verified"] and r["applied"] for r in report["rewrites"])


def test_end_to_end_refuses_another_accumulate(tmp_path):
    report = run(tmp_path, "def accumulate(a):\n    return a\n\n\n" + MIXED)
    (row,) = report["functions"][0]["dynamic"]["mechanical"]
    assert row["rewrite"] == "refused: the module redefines accumulate"
