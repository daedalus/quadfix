"""Tests for the counting-while pattern: `i = a; while i <= n: ...; i += 1`
is `for i in range(a, n + 1): ...` when `i` is dead after the loop."""

from __future__ import annotations

import pytest

import quadfix.acl as acl

COUNTING = "counting `while`"


def hints(src):
    return acl.extract_air(src).hints


def counting_hints(src):
    return [h for h in hints(src) if COUNTING in h]


def wrap(cond, step="i += 1", body="total += i", after="return total", init="i = 0"):
    lines = ["def f(n, xs, x):", "    total = 0"]
    if init:
        lines.append(f"    {init}")
    lines += [f"    while {cond}:", f"        {body}"]
    if step:
        lines.append(f"        {step}")
    lines.append(f"    {after}")
    return "\n".join(lines) + "\n"


# -- the pattern, by hand -------------------------------------------------------
@pytest.mark.parametrize(
    ("cond", "step", "expected"),
    [
        ("i <= n", "i += 1", "for i in range(0, n + 1)"),
        ("i < n", "i += 1", "for i in range(0, n)"),
        ("n >= i", "i += 1", "for i in range(0, n + 1)"),
        ("n > i", "i += 1", "for i in range(0, n)"),
        ("i < n", "i = i + 1", "for i in range(0, n)"),
        ("i < n", "i += 2", "for i in range(0, n, 2)"),
        ("i <= 9", "i += 1", "for i in range(0, 10)"),
        ("i < len(xs)", "i += 1", "for i in range(0, len(xs))"),
        ("i <= n", "i += x", "for i in range(0, n + 1, x)"),
        ("i <= n", "i = i + x", "for i in range(0, n + 1, x)"),
        ("i < n", "i += x", "for i in range(0, n, x)"),
    ],
)
def test_counting_while_is_range(cond, step, expected):
    found = counting_hints(wrap(cond, step))
    assert len(found) == 1 and expected in found[0], found


def test_start_and_variable_step_together():
    src = wrap("i <= n", step="i += x", init="i = s")
    assert "for i in range(s, n + 1, x)" in counting_hints(src)[0]
    src = wrap("i <= n", init="i = s")
    assert "for i in range(s, n + 1)" in counting_hints(src)[0]


def test_variable_step_hint_states_its_condition():
    assert "(when `x` > 0)" in counting_hints(wrap("i <= n", step="i += x"))[0]
    assert "when" not in counting_hints(wrap("i <= n", step="i += 2"))[0]


def test_hint_carries_the_line():
    found = counting_hints(wrap("i <= n"))
    assert found[0].startswith("line 4:")


def test_start_expression_is_kept():
    src = wrap("i < n", init="i = n // 2")
    assert "for i in range(n // 2, n)" in counting_hints(src)[0]


# -- control: a plain for loop is not reported (Rule 19) --------------------------
def test_for_range_has_no_counting_hint():
    src = "def f(n):\n    total = 0\n    for i in range(0, n + 1):\n        total += i\n    return total\n"
    assert counting_hints(src) == []


# -- falsification: each guard turns the hint off ----------------------------------
@pytest.mark.parametrize(
    ("name", "src"),
    [
        ("var read after the loop", wrap("i <= n", after="return total + i")),
        ("no initialisation", wrap("i <= n", init="")),
        ("no increment", wrap("i <= n", step="")),
        ("increment not last", wrap("i <= n", body="i += 1\n        total += i", step="")),
        ("zero step", wrap("i <= n", step="i += 0")),
        ("negative step", wrap("i <= n", step="i -= 1")),
        ("step is the variable", wrap("i <= n", step="i += i")),
        ("step rebound in body", wrap("i <= n", step="i += x", body="x += 1")),
        ("step mutated in body", wrap("i <= n", step="i += len(xs)", body="xs.append(i)")),
        ("step is a float literal", wrap("i <= n", step="i += 1.5")),
        ("step is a division", wrap("i <= n", step="i += x / 2")),
        ("var rebound in body", wrap("i <= n", body="i = i * 2")),
        ("continue skips the increment", wrap("i <= n", body="if i:\n            continue")),
        ("bound rebound in body", wrap("i <= n", body="n -= 1")),
        ("sequence grows in body", wrap("i < len(xs)", body="xs.append(i)")),
        ("not an ordering", wrap("i != n")),
        ("two variables", wrap("i < total")),
    ],
)
def test_guard_blocks_hint(name, src):
    assert counting_hints(src) == [], name


def test_break_is_allowed():
    src = wrap("i < n", body="if i == 3:\n            break")
    assert "range(0, n)" in counting_hints(src)[0]


def test_init_separated_by_comment_still_matches():
    src = wrap("i < n", init="i = 0  # start\n    # the loop")
    assert "range(0, n)" in counting_hints(src)[0]


# -- adversarial: nested counting loops are pairwise loops (Rule 23) ---------------
PAIRS_WHILE = (
    "def dup(a):\n"
    "    n = len(a)\n"
    "    i = 0\n"
    "    while i < n:\n"
    "        j = i + 1\n"
    "        while j < n:\n"
    "            if a[i] == a[j]:\n"
    "                return True\n"
    "            j += 1\n"
    "        i += 1\n"
    "    return False\n"
)
PAIRS_FOR = (
    "def dup(a):\n"
    "    n = len(a)\n"
    "    for i in range(0, n):\n"
    "        for j in range(i + 1, n):\n"
    "            if a[i] == a[j]:\n"
    "                return True\n"
    "    return False\n"
)


def pairwise(src):
    return [h.split(": ", 1)[1] for h in hints(src) if "pairwise loops" in h]


def test_while_pairs_hint_equals_for_pairs_hint():
    assert pairwise(PAIRS_FOR)  # control first
    assert pairwise(PAIRS_WHILE) == pairwise(PAIRS_FOR)


def test_increment_is_not_read_as_pair_sum():
    # `j += 1` holds a `+`; with `==` in the body it must not become a pair-sum hint
    assert "pair-sum" not in " ".join(pairwise(PAIRS_WHILE))


# -- equivalence, derived independently: run both forms ----------------------------
def as_for(cond_stop, step):
    return (
        "def f(n):\n    total = []\n"
        f"    for i in range(0, {cond_stop}, {step}):\n"
        "        total.append(i)\n    return total\n"
    )


def as_while(cond, step):
    return (
        "def f(n):\n    total = []\n    i = 0\n"
        f"    while {cond}:\n        total.append(i)\n        i += {step}\n    return total\n"
    )


def run(src, n):
    scope: dict = {}
    exec(src, scope)  # noqa: S102 - test-owned source
    return scope["f"](n)


def test_regression_variable_step_needs_positive_value():
    # x == 0 never ends the while, x < 0 empties the range: the hint says x > 0
    w = "def f(n, x):\n    r = []\n    i = 0\n    while i <= n:\n        r.append(i)\n        i += x\n    return r\n"
    r = "def f(n, x):\n    r = []\n    for i in range(0, n + 1, x):\n        r.append(i)\n    return r\n"
    for n in range(0, 9):
        for x in range(1, 5):
            assert run2(w, n, x) == run2(r, n, x), (n, x)


def run2(src, n, x):
    scope: dict = {}
    exec(src, scope)  # noqa: S102 - test-owned source
    if x < 1:  # the while would not terminate for x == 0 and runs away for x < 0
        return None
    return scope["f"](n, x)


@pytest.mark.parametrize("step", [1, 2, 3])
@pytest.mark.parametrize(("cond", "stop"), [("i < n", "n"), ("i <= n", "n + 1")])
def test_forms_agree_for_every_n(cond, stop, step):
    assert counting_hints(as_while(cond, step))
    for n in range(-3, 12):
        assert run(as_while(cond, step), n) == run(as_for(stop, step), n), (cond, step, n)
    # control: a form against itself
    assert run(as_for(stop, step), 5) == run(as_for(stop, step), 5)


def test_regression_dead_var_condition_is_needed():
    # `i` ends at n + 1 after the while but at n after the for: not equivalent
    w = "def f(n):\n    i = 0\n    while i <= n:\n        i += 1\n    return i\n"
    r = "def f(n):\n    i = 0\n    for i in range(0, n + 1):\n        pass\n    return i\n"
    assert run(w, 3) != run(r, 3)
    assert counting_hints(w) == []
