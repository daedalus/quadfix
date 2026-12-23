"""inputs.guess_model: growth inputs for functions the default model does not fit."""

from __future__ import annotations

import argparse
import random
import time

import pytest

import quadfix.acl as acl
from quadfix import inputs
from quadfix.analysis import guess_inputs, measure_target
from quadfix.common import load
from quadfix.growth import degree

SIZES = [50, 100, 200, 400]
BUDGET = 1_000_000

INT_PAIRS = """
def f(n):
    total = 0
    for i in range(n):
        for j in range(i):
            total += i ^ j
    return total
"""
INT_LOOP = """
def f(n):
    total = 0
    for i in range(n):
        total += i
    return total
"""
STRING_PAIRS = """
def f(s):
    s = s.lower()
    total = 0
    for x in s:
        for y in s:
            total += x == y
    return total
"""
MATRIX_SUM = """
def f(m):
    total = 0
    for i in range(len(m)):
        for j in range(len(m[0])):
            total += m[i][j]
    return total
"""
TWO_LISTS = """
def f(a, b):
    total = 0
    for x in a:
        for y in b:
            total += x == y
    return total
"""
SUBTRACT = """
def f(a, b):
    while a >= b:
        a -= b
    return a
"""
FOLLOW = """
def f(p):
    total = 0
    for i in range(len(p)):
        for j in range(i):
            total += p[p[j]] == i
    return total
"""


def analyzed(src, **opts):
    defaults = dict(
        function=None,
        run=True,
        rewrite=None,
        input_gen=None,
        sizes=SIZES,
        time_sizes=[500, 1000, 2000],
        budget=BUDGET,
    )
    report = acl.analyze_program("t.py", src, argparse.Namespace(**(defaults | opts)))
    return report["functions"][0]["dynamic"]


@pytest.mark.parametrize(
    ("src", "kinds", "steep"),
    [
        (INT_PAIRS, ("int n",), 2),
        (INT_LOOP, ("int n",), 1),
        (STRING_PAIRS, ("string",), 2),
        # every cell once: linear in the cells, though the loops nest
        (MATRIX_SUM, ("square int matrix, n cells",), 1),
        (TWO_LISTS, ("list of ints", "list of ints"), 2),
        (SUBTRACT, ("int n", "int up to n + 1"), 1),
        (FOLLOW, ("permutation of 0..n-1",), 2),
    ],
)
def test_guessed_shape_and_growth(src, kinds, steep):
    fn = load(src, "guess")
    assert guess_inputs(fn) is None  # the default model does not fit

    guess = inputs.guess_model(fn)
    assert guess.domain == ", ".join(kinds)
    assert degree(measure_target(fn, guess.model, SIZES, BUDGET)["label"]) == steep


@pytest.mark.parametrize(
    "src",
    [
        "def f(x):\n    return x.no_such_method()\n",
        "def f():\n    return 1\n",
        "def f(a, b, c, d, e):\n    return 1\n",
        "def f(*a):\n    return 1\n",
    ],
)
def test_no_model_when_nothing_runs(src):
    # falsification: a function every shape fails on gets no model
    assert inputs.guess_model(load(src, "none")) is None


def test_probing_is_bounded_in_time():
    # adversarial: every call sleeps, invisible to the line budget
    fn = load("def f(a, b, c):\n    import time\n\n    time.sleep(60)\n", "slow")
    start = time.perf_counter()
    assert inputs.guess_model(fn) is None
    assert time.perf_counter() - start < inputs.GUESS_SECONDS + 1


@pytest.mark.parametrize("kind", inputs.KINDS, ids=lambda k: k.name)
def test_inputs_are_seeded_and_linear_in_n(kind):
    def leaves(x):
        return sum(map(leaves, x)) + 1 if isinstance(x, (list, tuple)) else 1

    for n in (0, 1, 9, 4000):
        cases = kind.make(n, random.Random(n))
        assert cases == kind.make(n, random.Random(n))
        assert cases
        assert all(leaves(c) <= 4 * n + 4 for c in cases)


def test_report_names_the_guessed_inputs(capsys):
    dyn = analyzed(INT_PAIRS)
    assert dyn["input_model"] == "int n"
    assert degree(dyn["growth"]["label"]) == 2

    # control: the default model and --input-gen are not guesses
    default = "def f(a):\n    return sum(x * x for x in a) + len(a)\n"
    assert "input_model" not in analyzed(default)
    assert "input_model" not in analyzed(INT_PAIRS, input_gen="lambda n, rng: [(n,)]")


def test_guess_never_verifies_a_rewrite(tmp_path):
    # a guess is good enough to measure on, not to apply an edit on
    src = "def f(n):\n    t = 0\n    i = 0\n    while i < n:\n        t += i ^ 5\n        i += 1\n    return t\n"
    dyn = analyzed(src, rewrite=str(tmp_path / "out.py"), prove=None)
    assert dyn["input_model"] == "int n"
    assert dyn["mechanical"][0]["rewrite"].startswith("refused: no input model")
    assert not (tmp_path / "out.py").exists()
