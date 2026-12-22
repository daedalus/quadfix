"""`acc += piece` on bytes and tuples, and `acc = acc + piece`, copy everything
accumulated so far. Which forms copy was measured on CPython (4x the pieces:
16x the time when the form copies, 4x when it does not); every rule has a
control that must stay linear.
"""

from __future__ import annotations

import pytest
from timing import race

import quadfix.acl as acl

WHY = "copies everything accumulated so far"

# name -> (initial value, loop statement); `t` is the loop variable
COPIES = {
    "bytes +=": ('b""', "out += t"),
    "bytes = bytes +": ('b""', "out = out + t"),
    "bytes() call": ("bytes()", "out += t"),
    "raw bytes literal": ('rb""', "out += t"),
    "tuple +=": ("()", "out += (t,)"),
    "tuple() call": ("tuple()", "out += (t,)"),
    "list = list +": ("[]", "out = out + [t]"),
    "list prepend": ("[]", "out = [t] + out"),
    "str prepend": ('""', "out = t + out"),
    "str, two pieces": ('""', "out = out + t + t"),
    "parentheses": ('b""', "out = (out + t)"),
}

LINEAR = {
    "list += extends in place": ("[]", "out += [t]"),
    # CPython resizes a str with one reference in place
    "str +=": ('""', "out += t"),
    "str = str +": ('""', "out = out + t"),
    "int sum": ("0", "out += t"),
    "int = int +": ("0", "out = out + t"),
    "float sum": ("0.0", "out = t + out"),
    "bytearray +=": ("bytearray()", "out += t"),
    "doubling": ('b"x"', "out = out + out"),
}


def grow(init: str, stmt: str) -> str:
    return f"def f(a):\n    out = {init}\n    for t in a:\n        {stmt}\n    return out\n"


def concat_costs(air) -> list[dict]:
    return [h for h in air.hidden if WHY in h["why"]]


@pytest.mark.parametrize("name", COPIES)
def test_regression_accumulation_copies_are_quadratic(name):
    air = acl.extract_air(grow(*COPIES[name]))
    assert air.bound == "O(n^2)", air
    assert [h["line"] for h in concat_costs(air)] == [4]
    assert "concat" in air.tags
    assert any("line 4" in h and "join" in h for h in air.hints)


@pytest.mark.parametrize("name", LINEAR)
def test_accumulation_controls_stay_linear(name):
    air = acl.extract_air(grow(*LINEAR[name]))
    assert air.bound == "O(n)" and not concat_costs(air), air


# -- the literal piece names the type of an accumulator with no visible start --
def test_parameter_accumulator_typed_by_its_piece():
    air = acl.extract_air(
        "def f(a, out):\n    for t in a:\n        out = out + [t]\n    return out"
    )
    assert air.bound == "O(n^2)"


def test_parameter_accumulator_of_unknown_type_is_silent():
    # `out += b"x"` extends a bytearray in place: the piece alone proves nothing
    air = acl.extract_air('def f(a, out):\n    for t in a:\n        out += b"x"\n    return out')
    assert not concat_costs(air)


# -- adversarial: loops the accumulator does not grow over ---------------------
BOUNDED = {
    "reset each iteration": (
        'def f(a):\n    for t in a:\n        out = b""\n        out += t\n        g(out)\n'
    ),
    "loop variable": "def f(rows):\n    for row in rows:\n        row = row + [0]\n        g(row)\n",
    "flushed": (
        'def f(a):\n    out = b""\n    for t in a:\n        out += t\n'
        '        if len(out) > 64:\n            g(out)\n            out = b""\n'
    ),
    "constant loop": 'def f(a):\n    out = b""\n    for i in range(4):\n        out += a[i]\n    return out',
    "pad to a block": 'def f(a, k):\n    out = b""\n    while len(out) % k:\n        out += b"="\n    return out',
    "pad to a literal": 'def f(a):\n    s = ""\n    while len(s) < 8:\n        s = "0" + s\n    return s',
    "tuple of ints unpacked": (
        "def f(s):\n    for i in s:\n        for lo, hi in ((i, i), (i, i + 1)):\n"
        "            while hi < len(s):\n                hi += 1\n"
    ),
    "not in a loop": 'def f(a):\n    out = b""\n    out += a\n    return out',
    "returns at once": 'def f(a):\n    out = b""\n    for t in a:\n        out += t\n        return out',
    "nested function's own name": (
        'def f(a):\n    out = b""\n    def g(out):\n        return out\n'
        "    for t in a:\n        out = 0\n        out += t\n"
    ),
}


@pytest.mark.parametrize("name", BOUNDED)
def test_bounded_accumulators_are_not_flagged(name):
    assert not concat_costs(acl.extract_air(BOUNDED[name]))


def test_reset_per_outer_iteration_still_counts_the_inner_loop():
    src = (
        "def f(rows, a):\n    for r in rows:\n        out = b''\n"
        "        for t in a:\n            out += t\n        g(out)\n"
    )
    assert len(concat_costs(acl.extract_air(src))) == 1


def test_constant_inner_loop_grows_with_the_outer():
    src = (
        "def f(a):\n    out = b''\n    for t in a:\n"
        "        for i in range(4):\n            out += t\n    return out"
    )
    assert len(concat_costs(acl.extract_air(src))) == 1


# -- the claim itself: bytes += really loses to join ---------------------------
def test_bytes_accumulation_loses_to_join():
    pieces = [b"x" * 20] * 20_000
    slow = acl.load(grow(*COPIES["bytes +="]), "test:acc")
    joined, got, t_slow, t_fast = race(lambda: slow(pieces), lambda: b"".join(pieces))
    assert joined == got
    assert t_fast < t_slow
