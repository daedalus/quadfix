"""Mechanical rewrite for a growing local `seen` list:
`if x not in seen: seen.append(x)` -> a set kept alongside, int-guarded."""

from __future__ import annotations

import argparse

import pytest

import quadfix.acl as acl
from quadfix.mechanical import SET_MIN, mechanical_edits

PATTERN = "growing_membership"
SOURCE = (
    "def distinct_count(xs):\n"
    "    seen = []\n"
    "    for x in xs:\n"
    "        if x not in seen:\n"
    "            seen.append(x)\n"
    "    return len(seen) + 1\n"
)
ANNOTATED = SOURCE.replace("seen = []", "seen: list[int] = []")
NAN = float("nan")


def edits_of(src):
    fn = acl.ts_function(acl.ts_parse(src))
    return [e for e in mechanical_edits(fn) if e.pattern == PATTERN]


def apply_edits(src, es):
    data = src.encode()
    for e in sorted(es, key=lambda e: -e.start):
        data = data[: e.start] + e.text.encode() + data[e.end :]
    return data.decode()


def compiled(src, name="distinct_count"):
    scope = {}
    exec(src, scope)
    return scope[name]


def outcome(fn, xs):
    try:
        return "ok", fn(xs)
    except Exception as exc:
        return "raise", type(exc).__name__


def reference(xs):
    """Count distinct items by pairwise list membership, independently of the lib."""
    items = list(xs)
    return sum(1 for i, x in enumerate(items) if not any(y is x or y == x for y in items[:i]))


@pytest.mark.parametrize("src", [SOURCE, ANNOTATED])
def test_a_growing_seen_list_gets_a_set_alongside(src):
    es = edits_of(src)
    rewritten = apply_edits(src, es)
    assert "_seen_set = set() if " in rewritten
    assert "if x not in _seen_set:" in rewritten
    assert "_seen_set.add(x)" in rewritten
    assert "seen.append(x)" in rewritten
    assert "if _seen_set is not seen:" in rewritten


INTS = [
    [],
    [1],
    [0] * SET_MIN,
    list(range(-SET_MIN, SET_MIN)),
    [True, False] * SET_MIN,
]
OTHERS = [
    [0.5, NAN, 1.0] * SET_MIN,
    [[1]] * SET_MIN,
    ["a", 1] * SET_MIN,
    tuple(range(SET_MIN)),
    set(range(SET_MIN)),
    None,
]


def test_ints_match_the_definition():
    old = compiled(SOURCE)
    new = compiled(apply_edits(SOURCE, edits_of(SOURCE)))
    for xs in INTS:
        assert old(xs) == reference(xs) + 1  # control
        assert new(xs) == reference(xs) + 1


@pytest.mark.parametrize("xs", OTHERS)
def test_adversarial_values_outside_the_guard(xs):
    old = compiled(SOURCE)
    new = compiled(apply_edits(SOURCE, edits_of(SOURCE)))
    assert outcome(new, xs) == outcome(old, xs)


def test_short_lists_take_the_list_path():
    rewritten = apply_edits(SOURCE, edits_of(SOURCE))
    assert f"len(xs) >= {SET_MIN}" in rewritten
    calls = []
    scope = {"set": lambda: calls.append(1) or set()}
    exec(rewritten, scope)
    assert scope["distinct_count"]([1, 1, 2]) == 3
    assert calls == []


REFUSED = {
    "different expression": (
        "def f(xs):\n    seen = []\n    for x in xs:\n"
        "        if x not in seen:\n            seen.append(x + 1)\n    return len(seen)\n"
    ),
    "other append": (
        "def f(xs):\n    seen = []\n    for x in xs:\n        seen.append(x)\n"
        "        if x not in seen:\n            seen.append(x)\n    return len(seen)\n"
    ),
    "aliased": (
        "def f(xs):\n    seen = []\n    other = seen\n    for x in xs:\n"
        "        if x not in seen:\n            seen.append(x)\n"
        "    return len(seen) + len(other)\n"
    ),
    "other use": (
        "def f(xs):\n    seen = []\n    for x in xs:\n"
        "        if x not in seen:\n            seen.append(x)\n"
        "        print(seen)\n    return len(seen)\n"
    ),
    "two loops": (
        "def f(xs, ys):\n    seen = []\n    for x in xs:\n"
        "        if x not in seen:\n            seen.append(x)\n"
        "    for y in ys:\n        if y not in seen:\n            seen.append(y)\n"
        "    return len(seen)\n"
    ),
    "no loop": (
        "def f(xs):\n    seen = []\n    if xs not in seen:\n        seen.append(xs)\n"
        "    return len(seen)\n"
    ),
}


@pytest.mark.parametrize("name", REFUSED)
def test_refuses_non_canonical_shapes(name):
    assert edits_of(REFUSED[name]) == []


def options(out):
    return argparse.Namespace(
        function=None,
        run=True,
        rewrite=str(out),
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[250, 500, 1000, 2000],
        budget=1_000_000,
        sarif=None,
    )


def test_end_to_end_applies_and_is_linear(tmp_path):
    report = acl.analyze_program(str(tmp_path / "t.py"), SOURCE, options(tmp_path / "out.py"))
    dyn = report["functions"][0]["dynamic"]
    assert dyn["identified_as"] is None
    assert [m["pattern"] for m in dyn["mechanical"]] == [PATTERN]
    assert all(r["verified"] and r["applied"] for r in report["rewrites"])
    new = compiled((tmp_path / "out.py").read_text())
    assert new(list(range(100))) == 101
    assert new([1, 1, 2, 2]) == 3
    assert new([[1], [1], [2]]) == 3
