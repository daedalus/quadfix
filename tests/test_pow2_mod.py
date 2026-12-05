"""Tests for `x % (1 << y)` / `x % (2 ** y)` -> `x & ((1 << y) - 1)` matching."""

from __future__ import annotations

import pytest

import quadfix.acl as acl


def mask_hints(src):
    return [h for h in acl.extract_air(src).hints if "power-of-two modulus" in h]


@pytest.mark.parametrize(
    "expr",
    ["x % (1 << y)", "x % (2 ** y)", "x % (2**y)", "x % ((1) << y)", "(x) % (1 << (y))"],
)
def test_matches(expr):
    hs = mask_hints(f"def f(x, y):\n    return {expr}\n")
    assert len(hs) == 1 and "& ((1 << y) - 1)" in hs[0]


@pytest.mark.parametrize("stmt", ["x %= 1 << y", "x %= 2 ** y"])
def test_augmented(stmt):
    assert len(mask_hints(f"def f(x, y):\n    {stmt}\n    return x\n")) == 1


@pytest.mark.parametrize(
    "expr",
    ["x % (3 << y)", "x % (2 ** y + 1)", "x % (y << 1)", "x % 8", "x * (1 << y)"],
)
def test_ignores(expr):
    assert mask_hints(f"def f(x, y):\n    return {expr}\n") == []


def test_string_formatting_is_not_modulo():
    assert mask_hints('def f(y):\n    return "%d" % (1 << y)\n') == []


def test_equivalence_for_ints():
    for x in range(-40, 41):
        for y in range(0, 7):
            assert x % (1 << y) == x & ((1 << y) - 1) == x % (2**y)
