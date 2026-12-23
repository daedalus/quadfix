"""Growth inputs for functions that do not take a list of ints: which kinds of
arguments does fn accept?

Each kind makes inputs of total size about n (a matrix has n cells, not n rows),
so memory stays linear in n and growth is per item of input. An int is n itself:
growth in its value. A guess is only good enough to measure on: rewrites are
never verified against it."""

from __future__ import annotations

import itertools
import math
import random
import string
import time
from collections.abc import Callable, Iterable
from typing import NamedTuple

from .specs import shapes
from .targets import required_arity, trace_run

PROBE_SIZE = 9  # a 3 x 3 matrix
PROBE_BUDGET = 100_000
PROBE_SECONDS = 0.25  # one call
GUESS_SECONDS = 2.0  # all calls for one function
WORD_LENGTH = 3


class Kind(NamedTuple):
    name: str
    make: Callable[[int, random.Random], list]  # (n, rng) -> one argument per case


class Guess(NamedTuple):
    domain: str  # what the inputs are, for the report
    model: Callable[[int, random.Random], list[tuple]]


def _permutations(n: int, rng: random.Random) -> list[list[int]]:
    up = list(range(n))
    return [up, up[::-1], rng.sample(up, n)]


def _second_ints(n: int, _rng: random.Random) -> list[int]:
    """The other operand decides the cost: a - b runs a / b times, `% m` m times."""
    return [max(1, n // 4), 1, n + 1]


def _words(n: int, rng: random.Random, letters: str) -> list[str]:
    return ["".join(rng.choices(letters, k=WORD_LENGTH)) for _ in range(n)]


def _strings(n: int, rng: random.Random) -> list[str]:
    return ["a" * n, *("".join(rng.choices(s, k=n)) for s in ("ab", string.ascii_lowercase))]


def _matrices(n: int, rng: random.Random) -> list[list[list[int]]]:
    # quadfix false positive: reports O(n^2), but the side is sqrt(n): n cells per matrix.
    side = range(max(1, math.isqrt(n)))
    return [[[rng.randint(0, 9) for _ in side] for _ in side], [[1 for _ in side] for _ in side]]


def _pairs(n: int, _rng: random.Random) -> list[list[tuple[int, int]]]:
    """As intervals: a chain, then all nested, e.g. (0, 6), (1, 5), (2, 4)."""
    return [[(i, i + 1) for i in range(n)], [(i, 2 * n - i) for i in range(n)]]


def _paths(n: int, _rng: random.Random) -> list[list[list[int]]]:
    """Adjacency lists of the path 0 -> 1 -> ... -> n-1."""
    return [[[i + 1] if i + 1 < n else [] for i in range(n)]]


LIST = Kind("list of ints", shapes)
PERMUTATION = Kind("permutation of 0..n-1", _permutations)
INT = Kind("int n", lambda n, _rng: [n])
SECOND_INT = Kind("int up to n + 1", _second_ints)
MATRIX = Kind("square int matrix, n cells", _matrices)
PAIRS = Kind("list of int pairs", _pairs)
PATH = Kind("adjacency lists", _paths)
WORDS = Kind("list of strings", lambda n, rng: [_words(n, rng, "ab"), ["a" * WORD_LENGTH] * n])
STRING = Kind("string", _strings)

KINDS = (LIST, PERMUTATION, INT, SECOND_INT, MATRIX, PAIRS, PATH, WORDS, STRING)
ANY = tuple(k for k in KINDS if k is not SECOND_INT)
BASIC = (LIST, INT, MATRIX, STRING)


def _combinations(n_args: int | None) -> Iterable[tuple[Kind, ...]]:
    """Kinds to try per argument, strictest first: a string also runs where a
    matrix is meant ("ab"[0][0]), a matrix seldom where a string is."""
    # quadfix false positive: reports O(n^2), but it runs over the fixed BASIC kinds.
    if n_args in (1, 2):
        return itertools.product(ANY, repeat=n_args)
    if n_args == 3:
        return itertools.product(BASIC, repeat=n_args)
    if n_args == 4:
        return ((kind,) * n_args for kind in BASIC)
    return ()


def _later_ints(kinds: tuple[Kind, ...]) -> tuple[Kind, ...]:
    """Two ints are not both n: gcd(n, n) takes one step."""
    first = kinds.index(INT) if INT in kinds else len(kinds)
    return tuple(SECOND_INT if k is INT and i > first else k for i, k in enumerate(kinds))


def _model(kinds: tuple[Kind, ...]) -> Callable[[int, random.Random], list[tuple]]:
    def model(n, rng):
        # quadfix false positive: reports O(n^2) for cases x arguments, at most 5 x 4.
        columns = [kind.make(n, rng) for kind in kinds]
        # as many cases as the longest column has, the shorter ones repeated
        cases = range(max(map(len, columns)))
        return [tuple(column[i % len(column)] for column in columns) for i in cases]

    return model


def _accepts(fn: Callable, model: Callable) -> bool:
    return all(
        trace_run(fn, args, PROBE_BUDGET, PROBE_SECONDS)[0][0] == "ok"
        for args in model(PROBE_SIZE, random.Random(0))
    )


def guess_model(fn: Callable) -> Guess | None:
    """The first combination of argument kinds fn runs on without raising, or None
    if there is none within GUESS_SECONDS."""
    # quadfix false positive: reports O(n*fn), but the combinations are a fixed table and
    # each call is budgeted.
    deadline = time.monotonic() + GUESS_SECONDS
    for combination in _combinations(required_arity(fn)):
        kinds = _later_ints(combination)
        model = _model(kinds)
        if _accepts(fn, model):
            return Guess(", ".join(kind.name for kind in kinds), model)
        if time.monotonic() > deadline:
            return None
    return None
