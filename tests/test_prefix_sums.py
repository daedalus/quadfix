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


LOOP = "def f(a, b):\n    n = 0\n"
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


def test_end_to_end_refuses_another_accumulate(tmp_path):
    report = run(tmp_path, "def accumulate(a):\n    return a\n\n\n" + MIXED)
    (row,) = report["functions"][0]["dynamic"]["mechanical"]
    assert row["rewrite"] == "refused: the module redefines accumulate"
