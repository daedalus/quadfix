"""Recursion that AIR used to pass over in silence: a call to a module-level
recursive function, and a list copied at every level of a recursion.

Every rule has controls that must stay silent: halving recursions copy
O(n log n) in all, and a copy outside the recursion is paid once.
"""

from __future__ import annotations

import time

import pytest

import quadfix.acl as acl
from quadfix.air import CallGraph, ts_parse
from quadfix.targets import discover_functions

CAVEAT = "the bound ignores the recursion"
LEVEL = "at every recursive call"


def airs(src: str) -> dict:
    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    return {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}


def caveated(air) -> bool:
    return any(CAVEAT in u for u in air.uncertainties)


def copies(air) -> list[int]:
    return [h["line"] for h in air.hidden if LEVEL in h["why"]]


# -- calls to module-level recursive functions ---------------------------------

REC = "def rec(k):\n    return rec(k - 1) if k else 0\n"
CALLERS = {
    "direct": REC + "def f(n):\n    return rec(n)\n",
    "defined later": "def f(n):\n    return rec(n)\n" + REC,
    "through another function": REC
    + "def mid(n):\n    return rec(n)\ndef f(n):\n    return mid(n)\n",
    "mutual": "def f(n):\n    return g(n - 1) if n else 0\ndef g(n):\n    return f(n - 1) if n else 1\n",
    "in a nested helper": REC + "def f(n):\n    def h():\n        return rec(n)\n    return h()\n",
    "decorated": "@cache\n" + REC + "def f(n):\n    return rec(n)\n",
    "redefined under else": (
        "if FAST:\n    def rec(k):\n        return k\nelse:\n    def rec(k):\n"
        "        return rec(k - 1)\ndef f(n):\n    return rec(n)\n"
    ),
    "defined under if": "if FAST:\n    def rec(k):\n        return rec(k - 1)\ndef f(n):\n    return rec(n)\n",
}
SILENT = {
    "not recursive": "def g(n):\n    return n\ndef f(n):\n    return g(n)\n",
    "name only": REC + "def f(n):\n    return rec\n",
    "parameter shadows": REC + "def f(rec):\n    return rec(1)\n",
    "local shadows": REC + "def f(n):\n    rec = len\n    return rec(n)\n",
    "nested function shadows": REC
    + "def f(n):\n    def rec(k):\n        return k\n    return rec(n)\n",
    "method of the same name": REC + "def f(n):\n    return n.rec(1)\n",
    "in a comment and a string": REC + "def f(n):\n    # rec(1)\n    return 'rec(1)'\n",
}


@pytest.mark.parametrize("name", CALLERS)
def test_module_recursion_caveat_reaches_the_caller(name):
    assert caveated(airs(CALLERS[name])["f"])


@pytest.mark.parametrize("name", SILENT)
def test_module_recursion_controls_stay_silent(name):
    assert not caveated(airs(SILENT[name])["f"])


def test_enclosing_function_shadows_the_module_name():
    src = REC + (
        "def outer(n):\n    def rec(k):\n        return k\n"
        "    def f(m):\n        return rec(m)\n    return f(n)\n"
    )
    assert not caveated(airs(src)["outer.f"])


MAPPED = {
    "map": "def f(x):\n    return any(map(f, x)) if isinstance(x, list) else x\n",
    "map, two inputs": "def f(x, y):\n    return all(map(f, x, y)) if x else y\n",
    "filter": "def f(x):\n    return list(filter(f, x)) if isinstance(x, list) else x\n",
}
NOT_MAPPED = {
    "map of a builtin": "def f(x):\n    return any(map(str, x))\n",
    "mapped over, not called": "def f(x):\n    return any(map(str, f))\n",
    "parameter shadows": "def f(f, x):\n    return any(map(f, x))\n",
    "map redefined": "def map(g, x):\n    return x\ndef f(x):\n    return map(f, x)\n",
    "method of the same name": "class C:\n    def f(self, x):\n        return any(map(f, x))\n",
}


@pytest.mark.parametrize("name", MAPPED)
def test_regression_mapped_self_call_is_recursion(name):
    # dogfooding: adapters.has_bool was O(1) without a caveat, and measured ~n
    src = MAPPED[name] + "def g(x):\n    return f(x)\n"
    assert caveated(airs(src)["f"])
    assert caveated(airs(src)["g"])


@pytest.mark.parametrize("name", NOT_MAPPED)
def test_mapped_controls_stay_silent(name):
    assert not any(caveated(air) for air in airs(NOT_MAPPED[name]).values())


def test_self_recursion_is_reported_once():
    [caveat] = airs(REC)["rec"].uncertainties
    assert caveat.startswith("recursive:")


# -- copies at every level -----------------------------------------------------

COPIES = {
    "slice off the head": ("def f(a):\n    if not a:\n        return 0\n    return a[0] + f(a[1:])", 4),
    "slice off the tail": ("def f(a):\n    if not a:\n        return 0\n    return f(a[:-1]) + a[-1]", 4),
    "slice through a name": ("def f(a):\n    if not a:\n        return 0\n    b = a[1:]\n    return f(b)", 4),
    "keyword argument": ("def f(a, k):\n    return f(k=k, a=a[2:]) if a else k", 2),
    "star assignment": ("def f(a):\n    if not a:\n        return 0\n    x, *rest = a\n    return x + f(rest)", 4),
    "star pattern": (
        "def f(a):\n    match a:\n        case []:\n            return 0\n"
        "        case [x, *xs]:\n            return x + f(xs)",
        5,
    ),
    "list + result": ("def f(a, i):\n    if i == len(a):\n        return []\n    return [a[i]] + f(a, i + 1)", 4),
    "result + list": ("def f(n):\n    if n == 0:\n        return []\n    return f(n - 1) + [n]", 4),
    "str + result": ("def f(n):\n    return 'x' + f(n - 1) if n else ''", 2),
    "splat of the result": ("def f(n):\n    if n == 0:\n        return []\n    return [n, *f(n - 1)]", 4),
    "accumulator": ("def f(n, acc):\n    if n == 0:\n        return acc\n    return f(n - 1, acc + [n])", 4),
    "accumulator, splat": ("def f(n, acc):\n    if n == 0:\n        return acc\n    return f(n - 1, [n, *acc])", 4),
    "countdown through a name": (
        "def f(n):\n    if n == 0:\n        return []\n    k = n - 1\n    return [n] + f(k)",
        5,
    ),
}  # fmt: skip

CHEAP = {
    "index instead of a slice": "def f(a, i):\n    return a[i] + f(a, i + 1) if i < len(a) else 0",
    "halving slices": "def f(a):\n    m = len(a) // 2\n    return f(a[:m]) + f(a[m:]) if m else a",
    "quicksort": (
        "def f(a):\n    if not a:\n        return []\n    p, *rest = a\n"
        "    return f([x for x in rest if x < p]) + [p] + f([x for x in rest if x >= p])"
    ),
    "binary digits": "def f(n):\n    return f(n // 2) + [n % 2] if n else []",
    "binary digits with a depth": "def f(n, d):\n    return f(n // 2, d + 1) + [n % 2] if n else []",
    "tree walk with a depth": "def f(t, d):\n    return 'x' + f(t.next, d + 1) if t else ''",
    "child from a loop, depth": (
        "def f(t, d):\n    for c in t:\n        return [d] + f(c, d + 1)\n    return []"
    ),
    "tree walk": "def f(t):\n    return f(t.left) + [t.value] + f(t.right) if t else []",
    "numbers": "def f(n):\n    return f(n - 1) + n if n else 0",
    "two results of unknown type": "def f(n):\n    return f(n - 1) + f(n - 2) if n > 1 else n",
    "branching output": "def f(n):\n    return f(n - 1) + [n] + f(n - 1) if n else []",
    "accumulated number": "def f(n, acc):\n    return f(n - 1, acc + n) if n else acc",
    "bounded slice": "def f(a, n):\n    return f(a[1:3], n - 1) if n else a",
    "whole slice": "def f(a, n):\n    return f(a[0:], n // 2) if n else a",
    "copy outside the recursion": "def f(a, n):\n    b = a[1:]\n    return f(a, n - 1) if n else b",
    "slice of another call": "def f(a, n):\n    return g(a[1:]) + f(a, n - 1) if n else 0",
    "not recursive": "def f(a):\n    return [1] + g(a[1:])",
    "rebound name": "def f(a, n):\n    b = a[1:]\n    b = a\n    return f(b, n // 2) if n else 0",
}  # fmt: skip


@pytest.mark.parametrize("name", COPIES)
def test_copy_per_recursive_call_is_quadratic(name):
    src, line = COPIES[name]
    air = airs(src)["f"]
    assert air.bound == "O(n^2)", air
    assert copies(air) == [line]
    assert any(h.startswith(f"line {line}: ") and "recursive call" in h for h in air.hints)
    assert caveated(air)


@pytest.mark.parametrize("name", CHEAP)
def test_copy_controls_are_not_flagged(name):
    air = airs(CHEAP[name])["f"]
    assert not copies(air)
    # these two call themselves twice per level: exponential, but not by copying
    branches = name in ("two results of unknown type", "branching output")
    assert (air.bound == "O(2^n)") == branches, air


def test_two_copies_in_one_function_are_both_reported():
    src = "def f(a):\n    if not a:\n        return []\n    x, *rest = a\n    return [x] + f(rest)"
    assert sorted(copies(airs(src)["f"])) == [4, 5]


# -- the claim itself, on CPython: bytes copied, counted and not timed ---------
class Counted(list):
    """A list that counts the elements its slices copy."""

    copied = 0

    def __getitem__(self, i):
        got = super().__getitem__(i)
        if not isinstance(i, slice):
            return got
        Counted.copied += len(got)
        return Counted(got)


@pytest.mark.parametrize(
    ("name", "ratio"),
    [("slice off the head", 4), ("halving slices", 2)],
    ids=["flagged", "control"],
)
def test_falsification_flagged_recursion_really_copies_quadratically(name, ratio):
    src = COPIES[name][0] if name in COPIES else CHEAP[name]
    fn = acl.load(src, "test:recursion")

    def elements(n: int) -> int:
        Counted.copied = 0
        fn(Counted(range(n)))
        return Counted.copied

    # twice the input: 4x the elements when each level copies the rest, about 2x when halved
    assert elements(400) / elements(200) == pytest.approx(ratio, rel=0.2)


# -- adversarial: long chains and call cycles stay fast --------------------------
def test_adversarial_long_call_chains_finish():
    n = 3000
    chain = "def f(n):\n    return " + " + ".join(["f(n - 1)"] * n)
    ring = "".join(f"def g{i}(n):\n    return g{(i + 1) % n}(n)\n" for i in range(n))
    start = time.perf_counter()
    assert not copies(airs(chain)["f"])
    assert all(caveated(air) for air in airs(ring).values())
    assert time.perf_counter() - start < 10


# -- wiring: the report, and a cache shared by files that differ in the callee ----
def test_caveat_reaches_the_report_and_its_cache(tmp_path, monkeypatch, capsys):
    monkeypatch.chdir(tmp_path)
    caller = "def f(n):\n    return rec(n)\n"
    outputs = {}
    for callee in ("n", "rec(n - 1)"):
        (tmp_path / "p.py").write_text(f"{caller}def rec(n):\n    return {callee}\n")
        assert acl.main(["p.py", "--cache", "--json"]) == 0
        outputs[callee] = capsys.readouterr().out
    assert CAVEAT not in outputs["n"]
    assert "calls recursive `rec`" in outputs["rec(n - 1)"]
