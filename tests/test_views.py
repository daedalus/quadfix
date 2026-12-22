"""Methods that ignore their receiver, and functions that read one attribute of
each item: analysed and rewritten like plain functions over plain lists."""

from __future__ import annotations

import argparse
import itertools
from typing import NamedTuple

import pytest

import quadfix.acl as acl

BODY = """
{pad}for i in range(len({a})):
{pad}    for j in range(i + 1, len({a})):
{pad}        if {a}[i]{attr} + {a}[j]{attr} == t:
{pad}            return (i, j)
{pad}return None
"""
PRICES = "def f(items, t):" + BODY.format(pad="    ", a="items", attr=".price")
METHOD = "class C:\n    def f(self, a, t):" + BODY.format(pad=" " * 8, a="a", attr="")


def analyzed(tmp_path, src, rewrite=False, prove=None, input_gen=None):
    path = tmp_path / "prog.py"
    path.write_text(src)
    opts = argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(tmp_path / "out.py") if rewrite else None,
        input_gen=input_gen,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000],
        budget=3_000_000,
        prove=prove,
    )
    return acl.analyze_program(str(path), src, opts)


def dynamic_of(tmp_path, src):
    return analyzed(tmp_path, src)["functions"][-1]["dynamic"]


def module(src):
    namespace = {}
    exec(compile(src, "<out>", "exec"), namespace)  # noqa: S102 - test sources
    return namespace


def rewritten(tmp_path, src):
    (row,) = analyzed(tmp_path, src, rewrite=True)["rewrites"]
    assert row["verified"] and row["applied"], row["counterexample"]
    assert row["growth"]["label"] == "~n"
    return module((tmp_path / "out.py").read_text())


def outcome(fn, *args):
    try:
        return repr(fn(*args))
    except Exception as exc:  # noqa: BLE001 - the type is the behaviour
        return type(exc).__name__


# --------------------------------------------------------------------- methods


@pytest.mark.parametrize("kind", ["plain", "static", "class", "nested"])
def test_method_is_rewritten(tmp_path, kind):
    src = {
        "plain": METHOD,
        "static": METHOD.replace("    def f(self, a", "    @staticmethod\n    def f(a"),
        "class": METHOD.replace("    def f(self", "    @classmethod\n    def f(cls"),
        "nested": "class Out:\n" + "\n".join("    " + line for line in METHOD.split("\n")) + "\n",
    }[kind]
    get = lambda ns: ns["Out"].C().f if kind == "nested" else ns["C"]().f  # noqa: E731
    old, new = get(module(src)), get(rewritten(tmp_path, src))
    for n in range(4):
        for a in itertools.product((-1, 0, 2, 1.5), repeat=n):
            assert outcome(old, list(a), 1) == outcome(old, list(a), 1)  # control
            assert outcome(new, list(a), 1) == outcome(old, list(a), 1)


@pytest.mark.parametrize(
    "src",
    [
        METHOD.replace("== t:", "== t + self.x:"),
        METHOD.replace("return None", "return super().f(a, t)"),
        "def g():\n    def f(a, t):" + BODY.format(pad=" " * 8, a="a", attr=""),
        METHOD.replace("    def f", "    @property\n    def f"),
    ],
    ids=["reads_self", "super", "closure", "property"],
)
def test_other_nested_functions_are_skipped(tmp_path, src):
    assert "skipped" in dynamic_of(tmp_path, src)


def test_same_name_in_module_and_class(tmp_path):
    # both helpers live at module level: C.f and C_f must not share one
    src = METHOD + "\ndef C_f(a, k):\n    return [max(a[i:i+k]) for i in range(len(a) - k + 1)]\n"
    src = src.replace("[max", "[\n        max").replace(") for i", ")\n        for i")
    report = analyzed(tmp_path, src, rewrite=True)
    assert len(report["rewrites"]) == 2
    assert all(r["applied"] for r in report["rewrites"])
    out = module((tmp_path / "out.py").read_text())
    assert out["C"]().f([1, 2, 3], 5) == (1, 2)
    assert out["C_f"]([1, 3, 2], 2) == [3, 3]


# ------------------------------------------------------------------ attributes


class Item:
    def __init__(self, price):
        self.price = price


class Slotted:
    __slots__ = ("price",)

    def __init__(self, price):
        self.price = price


class Pair(NamedTuple):
    price: object


class Logged:
    """Every read is visible to the program."""

    reads = 0

    def __init__(self, price):
        self._price = price

    @property
    def price(self):
        type(self).reads += 1
        return self._price


class Dynamic:
    reads = 0

    def __init__(self, price):
        self._price = price

    def __getattr__(self, name):
        type(self).reads += 1
        return self._price


@pytest.mark.parametrize("make", [Item, Slotted, Pair, Logged, Dynamic])
def test_attribute_rewrite_is_equivalent(tmp_path, make):
    old, new = module(PRICES)["f"], rewritten(tmp_path, PRICES)["f"]
    for n in range(4):
        for prices in itertools.product((-1, 0, 2, 1.5, "x"), repeat=n):
            seen = []
            for fn in (old, old, new):  # old twice: the control
                if hasattr(make, "reads"):
                    make.reads = 0
                got = outcome(fn, [make(p) for p in prices], 1)
                seen.append((got, getattr(make, "reads", 0)))
            assert seen[0] == seen[1] == seen[2], prices


def test_attribute_missing_after_the_answer(tmp_path):
    # the original returns before it reaches the row without a price
    new = rewritten(tmp_path, PRICES)["f"]
    assert new([Item(1), Item(2), object()], 3) == (0, 1)
    assert outcome(new, [Item(1), object()], 3) == "AttributeError"


def test_attribute_rewrite_takes_the_fast_path(tmp_path):
    out = rewritten(tmp_path, PRICES)
    calls = []
    fast = out["_quadfix_f"]
    out["_quadfix_f"] = lambda *args: calls.append(args) or fast(*args)
    assert out["f"]([Item(p) for p in (5, 1, 2)], 3) == (1, 2)
    assert calls == [([5, 1, 2], 3)]


@pytest.mark.parametrize(
    "src",
    [
        "def f(rows):\n    seen = []\n    for r in rows:\n        if r.id in seen:\n"
        "            return True\n        seen.append(r.id)\n    return False\n",
        "def f(rows):\n    for i, r in enumerate(rows):\n        for s in rows[i + 1:]:\n"
        "            if r.id == s.id:\n                return True\n    return False\n",
        "def f(rows):\n    for i in range(len(rows)):\n        x = rows[i]\n"
        "        for j in range(i):\n            y = rows[j]\n            if x.id == y.id:\n"
        "                return True\n    return False\n",
    ],
    ids=["for", "enumerate_slice", "alias"],
)
def test_ways_to_read_an_item(tmp_path, src):
    # `in seen` finds a NaN by identity: not quite `duplicate`, and withheld. The
    # output must agree either way
    report = analyzed(tmp_path, src, rewrite=True)
    assert report["functions"][0]["dynamic"]["columns"] == {"rows": "id"}
    (row,) = report["rewrites"]
    assert row["applied"] or "in seen" in src, row["counterexample"]
    old, new = module(src)["f"], module((tmp_path / "out.py").read_text())["f"]
    Id = type("Id", (Item,), {"id": property(lambda self: self.price)})
    for n in range(4):
        for ids in itertools.product((0, 1, 1.5, "x"), repeat=n):
            plain = [argparse.Namespace(id=i) for i in ids]
            assert outcome(new, plain) == outcome(old, plain)
            assert outcome(new, list(map(Id, ids))) == outcome(old, list(map(Id, ids)))


def test_method_over_attributes_with_an_adapter(tmp_path):
    src = "class C:\n    def f(self, t, items):" + BODY.format(
        pad=" " * 8, a="items", attr=".price"
    ).replace("(i, j)", "True").replace("None", "False")
    old, new = module(src)["C"]().f, rewritten(tmp_path, src)["C"]().f
    for prices in itertools.product((0, 1, 2), repeat=3):
        rows = [Item(p) for p in prices]
        assert new(3, rows) is old(3, rows)


def test_attribute_rewrite_is_provable(tmp_path):
    pytest.importorskip("z3")
    src = (
        "def f(rows, k):\n    out = []\n    for i in range(len(rows) - k + 1):\n"
        "        out.append(max([r.price for r in rows[i:i + k]]))\n    return out\n"
    )
    (row,) = analyzed(tmp_path, src, rewrite=True, prove=3)["rewrites"]
    assert row["proof"]["status"] == "proved"


# ---------------------------------------------------------------- falsification


@pytest.mark.parametrize(
    "old, new",
    [
        ("items[j].price ==", "items[j].cost =="),  # two attributes
        ("items[j].price ==", "items[j].price() =="),  # a call
        ("return (i, j)", "return items[i]"),  # the item itself
        ("return (i, j)", "items[i].price = 0"),  # a write
        ("return (i, j)", "items.sort()"),  # the list changes
        ("return (i, j)", "return (lambda: items)()"),  # escapes
        ("return None", "return items is None"),
    ],
)
def test_other_uses_are_no_column(old, new):
    src = PRICES.replace(old, new)
    assert src != PRICES
    node = acl.ts_function(acl.ts_parse(PRICES))
    assert acl.item_columns(node, 0) == {0: "price"}  # control
    assert acl.item_columns(acl.ts_function(acl.ts_parse(src)), 0) == {}


def test_reused_name_is_no_column():
    src = "def f(rows, other):\n    for r in rows:\n        r.x\n    for r in other:\n        r.x\n    r = 1\n"
    assert acl.item_columns(acl.ts_function(acl.ts_parse(src)), 0) == {}


def test_near_miss_attribute_function(tmp_path):
    src = PRICES.replace("== t:", "== t and t != 0:")
    assert dynamic_of(tmp_path, src)["identified_as"] is None


# ------------------------------------------------------------------ adversarial


def test_runaway_method_is_stopped(tmp_path):
    src = "class C:\n    def f(self, a):\n        while True:\n            a = [x for x in a]\n"
    dynamic = analyzed(tmp_path, src)["functions"][0]["dynamic"]
    assert dynamic["identified_as"] is None


def test_input_gen_passes_the_users_own_rows(tmp_path):
    src = "class Row:\n    def __init__(self, p):\n        self.price = p\n\n" + PRICES
    gen = "lambda n, rng: [([type('R', (), {'price': i})() for i in range(n)], -1)]"
    dynamic = analyzed(tmp_path, src, input_gen=gen)["functions"][-1]["dynamic"]
    assert dynamic["identified_as"] == "two_sum"
    assert dynamic["growth"]["label"] == "~n^2"
