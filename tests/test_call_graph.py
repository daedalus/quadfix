"""The cost of a called function reaches its callers: the module's calls as a DAG,
callees first. Each rule has a control that must stay linear: a call that gets new
data on every pass walks each piece once, whatever the callee does with it.
"""

from __future__ import annotations

import ast
import random
import time

import pytest

import quadfix.acl as acl
from quadfix.air import CallGraph, ts_parse
from quadfix.targets import discover_functions


def airs(src: str) -> dict:
    tree = ts_parse(src)
    graph = CallGraph(tree.root_node)
    return {t.qualname: graph.air(t.node, t.qualname) for t in discover_functions(tree)}


TOTAL = "def total(a):\n    t = 0\n    for x in a:\n        t += x\n    return t\n"

QUADRATIC = {
    "module function in a comprehension": TOTAL + "def f(a):\n    return [total(a) for _ in a]\n",
    "defined after its caller": "def f(a):\n    return [total(a) for _ in a]\n" + TOTAL,
    "in a for loop": TOTAL + "def f(a):\n    for x in a:\n        g(x, total(a))\n",
    "through a second function": (
        TOTAL + "def mid(b):\n    return total(b)\ndef f(a):\n    return [mid(a) for _ in a]\n"
    ),
    "sibling nested functions": (
        "def f(a):\n    def inner():\n        for x in a:\n            pass\n"
        "    def outer():\n        inner()\n    for y in a:\n        outer()\n"
    ),
    "one builtin pass": (
        "def mean(a):\n    return sum(a) / len(a)\ndef f(a):\n    return [x - mean(a) for x in a]\n"
    ),
    "membership in the callee": (
        "def has(out: list, x):\n    return x in out\n"
        "def f(a):\n    out = []\n    for x in a:\n        if not has(out, x):\n"
        "            out.append(x)\n    return out\n"
    ),
    "keyword argument": TOTAL + "def f(b):\n    return [total(a=b) for _ in b]\n",
    "loop over a local made from the argument": (
        "def g(a):\n    rows = sorted(a)\n    for r in rows:\n        h(r)\n"
        "def f(a):\n    for _ in a:\n        g(a)\n"
    ),
    "loop over a list filled in the callee": (
        "def g(a):\n    out = []\n    for x in a:\n        out.append(x)\n"
        "    for y in out:\n        h(y)\ndef f(a):\n    for _ in a:\n        g(a)\n"
    ),
    "called from a method": TOTAL + "class C:\n    def f(self, a):\n        return [total(a) for _ in a]\n",
    "prefix of a closure's list": (
        "def f(a):\n    def upto(i):\n        return sum(a[:i])\n"
        "    return [upto(i) for i in range(len(a))]\n"
    ),
    "rest of the list from an index": (
        "def rest(a, i):\n    for j in range(i + 1, len(a)):\n        h(a[j])\n"
        "def f(a):\n    for i in range(len(a)):\n        rest(a, i)\n"
    ),
    "field of self in a nested function": (
        "class C:\n    def f(self, a):\n        def names():\n"
        "            return [x for x in self.items]\n        return [names() for _ in a]\n"
    ),
    "field of self that the nested function also fills": (
        "class C:\n    def f(self, a):\n        def add(x):\n            self.items.append(x)\n"
        "            return {y for y in self.items}\n        return [add(x) for x in a]\n"
    ),
    "nested default argument": (
        "def f(a):\n    def g(b=a):\n        return [x for x in b]\n    return [g() for _ in a]\n"
    ),
    "square root of a counter argument": (
        "def divisors(k):\n    r = math.isqrt(k)\n"
        "    return sum(1 for d in range(1, r + 1) if k % d == 0)\n"
        "def f(n):\n    return [divisors(k) for k in range(n)]\n"
    ),
    "counter argument": (
        "def spin(k):\n    for i in range(k):\n        h(i)\n"
        "def f(n):\n    for i in range(n):\n        spin(i)\n"
    ),
}  # fmt: skip

LINEAR = {
    "row of the loop": TOTAL + "def f(rows):\n    return [total(row) for row in rows]\n",
    "field of the loop variable": TOTAL + "def f(rows):\n    return [total(r.cells) for r in rows]\n",
    "made from the loop variable": (
        TOTAL + "def f(rows):\n    for r in rows:\n        cells = r.read()\n        total(cells)\n"
    ),
    "worklist": (
        "def kids(node):\n    return [k for k in node.children]\n"
        "def f(stack):\n    while stack:\n        node = stack.pop()\n        stack.extend(kids(node))\n"
    ),
    "row through a second function": (
        TOTAL + "def mid(b):\n    return total(b)\ndef f(rows):\n    return [mid(r) for r in rows]\n"
    ),
    "one call": TOTAL + "def f(a):\n    return total(a)\n",
    "two calls in a row": TOTAL + "def f(a):\n    return total(a) + total(a)\n",
    "module constant in the callee": (
        "NAMES = ['a']\ndef g(x):\n    return [n for n in NAMES if n == x]\n"
        "def f(a):\n    return [g(x) for x in a]\n"
    ),
    "module constant as the argument": (
        "NAMES = ['a']\n" + TOTAL + "def f(a):\n    return [total(NAMES) for _ in a]\n"
    ),
    "drawn count": (
        "def g(rng):\n    return [1 for _ in range(rng.randint(1, 3))]\n"
        "def f(rng, a):\n    return [g(rng) for _ in a]\n"
    ),
    "count read by a call": (
        "def g(data):\n    size = read_int(data)\n    return [h(data) for _ in range(size)]\n"
        "def f(a, data):\n    return [g(data) for _ in a]\n"
    ),
    "popped argument": (
        TOTAL + "def f(todo, a):\n    for _ in a:\n        total(todo.pop())\n"
    ),
    "variadic parameter": (
        "def join(*parts):\n    return [p for p in parts]\n"
        "def f(a, base):\n    return [join(base, x) for x in a]\n"
    ),
    "pair written out": (
        TOTAL + "def f(a, b):\n    return [total((a, b)) for _ in a]\n"
    ),
    "fixed window in the callee": (
        "def g(a, i):\n    return [x for x in a[i : i + 3]]\n"
        "def f(a):\n    return [g(a, i) for i in range(len(a))]\n"
    ),
    "pair written out in the callee": (
        "def g(a, b):\n    return [x for x in (a, b)]\ndef f(a, b):\n    return [g(a, b) for _ in a]\n"
    ),
    "local of fixed length in the callee": (
        "def g(a, i):\n    parts = [h(x) for x in a[i : i + 3]]\n    return None in parts\n"
        "def f(a):\n    return [g(a, i) for i in range(len(a))]\n"
    ),
    "table of counts in the callee": (
        "def g(c):\n    seen = [0] * 26\n    seen[c] = 1\n    return sum(seen)\n"
        "def f(a):\n    return [g(c) for c in a]\n"
    ),
    "literal argument": (
        "def spin(k):\n    for i in range(k):\n        h(i)\ndef f(a):\n    for x in a:\n        spin(3)\n"
    ),
    "default argument": (
        "def spin(x, k=3):\n    for i in range(k):\n        h(i)\ndef f(a):\n    for x in a:\n        spin(x)\n"
    ),
    "cached": "@cache\n" + TOTAL + "def f(a):\n    return [total(a) for _ in a]\n",
    "shadowed by a parameter": TOTAL + "def f(a, total):\n    return [total(a) for _ in a]\n",
    "shadowed by a local": TOTAL + "def f(a):\n    total = len\n    return [total(a) for _ in a]\n",
    "method of the same name": TOTAL + "def f(a):\n    return [a.total(a) for _ in a]\n",
    "passed on, not called": TOTAL + "def f(a):\n    return [g(total, x) for x in a]\n",
    "returns at once": TOTAL + "def f(a):\n    for x in a:\n        return total(a)\n",
    "short while walk": (
        "def find(p, x):\n    while p[x] != x:\n        x = p[x]\n    return x\n"
        "def f(a, p):\n    return [find(p, x) for x in a]\n"
    ),
}  # fmt: skip


def caller(src: str):
    found = airs(src)
    return found["C.f"] if "C.f" in found else found["f"]


@pytest.mark.parametrize("name", QUADRATIC)
def test_callee_cost_multiplies_the_callers_loop(name):
    air = caller(QUADRATIC[name])
    assert air.bound == "O(n^2)", air
    assert air.inherited is None  # the product is made here
    assert any("walks the same data on every pass" in h for h in air.hints), air.hints


@pytest.mark.parametrize("name", LINEAR)
def test_callee_controls_stay_linear(name):
    air = caller(LINEAR[name])
    assert air.bound in ("O(n)", "O(1)"), air
    assert not any("walks the same data" in h for h in air.hints)


# -- one slow function is one finding ------------------------------------------
PAIRS = "def pairs(a):\n    for x in a:\n        for y in a:\n            g(x, y)\n"


def test_bound_of_a_callee_is_passed_on_and_attributed():
    src = PAIRS + "def f(a):\n    return pairs(a)\ndef main(a):\n    f(a)\n"
    found = airs(src)
    assert [found[n].bound for n in ("pairs", "f", "main")] == ["O(n^2)"] * 3
    assert [found[n].inherited for n in ("pairs", "f", "main")] == [None, "pairs", "f"]


def test_own_quadratic_loop_is_not_attributed_to_a_callee():
    own = (
        PAIRS
        + "def f(a):\n    pairs(a)\n    for x in a:\n        for y in a:\n            g(x, y)\n"
    )
    assert airs(own)["f"].inherited is None


def _main(tmp_path, monkeypatch, src: str, *args: str) -> int:
    monkeypatch.chdir(tmp_path)
    (tmp_path / "p.py").write_text(src)
    return acl.main(["p.py", *args])


def test_only_the_slow_function_is_a_finding(tmp_path, monkeypatch, capsys):
    src = PAIRS + "def f(a):\n    return pairs(a)\n"
    assert _main(tmp_path, monkeypatch, src, "--fail-on", "quadratic") == 1
    out = capsys.readouterr()
    lines = [x for x in (out.out + out.err).splitlines() if "quadfix.quadratic" in x]
    assert len(lines) == 1 and "`pairs`" in lines[0]
    _main(tmp_path, monkeypatch, src)
    assert "estimated bound: O(n^2) (from `pairs`)" in capsys.readouterr().out


def test_suppressed_callee_costs_its_callers_nothing(tmp_path, monkeypatch):
    tagged = PAIRS.replace("def pairs(a):\n", "def pairs(a):\n    # quadfix false positive: tiny\n")
    src = tagged + "def f(a):\n    for x in a:\n        pairs(a)\n"
    assert _main(tmp_path, monkeypatch, src, "--fail-on", "quadratic") == 0


def test_cached_result_follows_an_edited_callee(tmp_path, monkeypatch, capsys):
    call = "def f(a):\n    return [g(a) for _ in a]\n"
    bodies = {"len(a)": 0, "sum(x for x in a)": 1}
    for body, status in bodies.items():
        src = call + f"def g(a):\n    return {body}\n"
        assert _main(tmp_path, monkeypatch, src, "--cache", "--fail-on", "quadratic") == status
    capsys.readouterr()


# -- the graph against Python's own parser ---------------------------------------
def _random_module(rng: random.Random) -> str:
    names = [f"g{i}" for i in range(rng.randint(2, 9))]
    return "".join(
        f"def {n}(a):\n    return [{', '.join(f'{c}(a)' for c in rng.sample(names, rng.randint(0, 2)))}]\n"
        for n in names
    )


def _reaches_cycle(src: str) -> set[str]:
    calls = {
        f.name: {c.func.id for c in ast.walk(f) if isinstance(c, ast.Call)}
        for f in ast.parse(src).body
    }
    reach = {n: set(c) for n, c in calls.items()}
    for _ in calls:
        reach = {n: r.union(*(reach[m] for m in r)) for n, r in reach.items()}
    cyclic = {n for n in calls if n in reach[n]}
    return {n for n in calls if n in cyclic or reach[n] & cyclic}


@pytest.mark.parametrize("seed", range(60))
def test_random_call_graphs_match_a_transitive_closure(seed):
    src = _random_module(random.Random(seed))
    got = {
        n for n, air in airs(src).items() if any("ignores the recursion" in u for u in air.uncertainties)
    }  # fmt: skip
    assert got == _reaches_cycle(src)


# -- falsification: the flagged product is really paid -----------------------------
@pytest.mark.parametrize(
    ("src", "ratio"),
    [
        (QUADRATIC["module function in a comprehension"], 4),
        (LINEAR["two calls in a row"], 2),
    ],
    ids=["flagged", "control"],
)
def test_falsification_flagged_calls_grow_quadratically(src, ratio):
    space: dict = {}
    exec(src, space)  # noqa: S102 - the test's own source
    fn = space["f"]

    class Counted(list):
        walked = 0

        def __iter__(self):
            for x in super().__iter__():
                Counted.walked += 1
                yield x

    def steps(n: int) -> int:
        Counted.walked = 0
        fn(Counted(range(n)))
        return Counted.walked

    assert steps(200) / steps(100) == pytest.approx(ratio, rel=0.1)


# -- adversarial shapes ----------------------------------------------------------
def test_adversarial_long_chains_and_fans_finish():
    n = 2000
    chain = "".join(f"def g{i}(a):\n    return [g{i + 1}(a) for _ in a]\n" for i in range(n))
    fan = TOTAL + "def f(a):\n" + "    total(a)\n" * n
    clique = "".join(
        f"def h{i}(a):\n" + "".join(f"    h{j}(a)\n" for j in range(60)) for i in range(60)
    )
    start = time.perf_counter()
    assert airs(chain + TOTAL)["g0"].bound != "O(n)"
    assert airs(fan)["f"].bound == "O(n)"
    assert len(airs(clique)) == 60
    assert time.perf_counter() - start < 20
