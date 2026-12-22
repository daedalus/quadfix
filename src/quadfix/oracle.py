"""The analysed function as its own specification, for code no built-in spec matches.

CEGIS needs only an oracle and inputs. Here the oracle is the user's function, and
the inputs are a default domain (lists of ints) or the --input-gen model. A
candidate that passes agrees with the function on those inputs: no more is claimed.
"""

from __future__ import annotations

import itertools
import random
import time
from collections.abc import Callable, Iterable
from typing import NamedTuple

from .common import is_unknown, lists
from .specs import Spec, shapes
from .targets import required_arity, trace_run

CASE_SEED = 1234
SMALL_ITEMS = (-1, 0, 1, 2)
SMALL_LENGTH = {1: 5, 2: 4}  # longest exhaustive list, by number of arguments
RANDOM_LISTS = 200
SHAPE_SIZES = (24, 48)  # past the length cutovers inside sketches (count_map: 16)
SHAPE_WINDOWS = (2, 16)
MODEL_SIZES = range(41)  # --input-gen is asked for these sizes...
MODEL_SEEDS = 4  # ... this many times each
MIN_ORACLE_CASES = 100  # fewer distinct inputs are no evidence
ORACLE_SECONDS = 10.0  # wall clock for all oracle calls together


class OracleCases(NamedTuple):
    domain: str  # what the inputs are, for the report
    args: list[tuple]


def _observed(fn: Callable) -> Callable:
    """fn's result and its arguments afterwards, as text. Text, since `==` belongs
    to the program (an object may equal everything) and 1 == True; built inside
    the call, so a slow __repr__ is budgeted like the rest."""

    def observed(*args):
        result = repr(fn(*args))
        return result, repr(args)

    return observed


class TargetSpec(Spec):
    """A Spec whose expected values are what the analysed function returned."""

    def __init__(self, name: str, arity: int, cases: list[tuple], budget: int, raised: int):
        super().__init__(name, arity, "the analysed function itself", None, None, None, None)
        self._cases = (cases, [])
        self.budget = budget
        self.raised = raised  # inputs the function raised on: not compared

    def behaviour(self, fn: Callable, args: tuple):
        return trace_run(_observed(fn), args, self.budget)[0]


def _int_lists(n_args: int, rng: random.Random) -> Iterable[list]:
    """Every short list over SMALL_ITEMS, random ones, then the growth shapes."""
    # quadfix false positive: reports O(n^2), but every loop runs over a fixed constant,
    # not over the analysed program's size.
    yield from lists(SMALL_ITEMS, 0, SMALL_LENGTH[n_args])
    for _ in range(RANDOM_LISTS):
        yield [rng.randint(-9, 9) for _ in range(rng.randint(5, 40))]
    for n in SHAPE_SIZES:
        yield from shapes(n, rng, low=-5)


def _windows(a: list, rng: random.Random) -> Iterable[int]:
    """Second arguments for a: all of 1..len(a) + 1 if short, else a few."""
    if len(a) <= SMALL_LENGTH[2]:
        return range(1, len(a) + 2)
    return {rng.randint(1, len(a) + 1), *SHAPE_WINDOWS}


def _model_args(model: Callable, n: int, seed: int) -> list[tuple]:
    try:
        return list(model(n, random.Random(seed)))
    except Exception:  # noqa: BLE001 - a user's generator need not support small sizes
        return []


def oracle_cases(fn: Callable, user_model: Callable | None) -> OracleCases | None:
    """Distinct inputs to compare on, from --input-gen if given, else the default
    domain; None when there is no domain for fn's number of arguments."""
    # quadfix false positive: reports O(n^2) for seeds x sizes, both fixed constants.
    n_args = required_arity(fn)
    rng = random.Random(CASE_SEED)
    found: Iterable[tuple]
    if user_model is not None:
        domain = "--input-gen inputs"
        found = itertools.chain.from_iterable(
            _model_args(user_model, n, seed) for seed in range(MODEL_SEEDS) for n in MODEL_SIZES
        )
    elif n_args == 1:
        domain = "lists of ints"
        found = ((a,) for a in _int_lists(1, rng))
    elif n_args == 2:
        domain = "lists of ints with an int k >= 1"
        found = ((a, k) for a in _int_lists(2, rng) for k in _windows(a, rng))
    else:
        return None
    return OracleCases(domain, list({repr(args): args for args in found}.values()))


def _run_oracle(fn: Callable, cases: list[tuple], budget: int, total: int) -> list | None:
    """fn's behaviour on each case, twice over; None once a call is stopped or all
    of them together pass `total` lines or ORACLE_SECONDS."""
    observed = _observed(fn)
    deadline = time.monotonic() + ORACLE_SECONDS
    results = []
    for args in itertools.chain(cases, cases):
        got, lines = trace_run(observed, args, budget)
        total -= lines
        if is_unknown(got) or total < 0 or time.monotonic() > deadline:
            return None
        results.append(got)
    return results


def target_oracle(
    fn: Callable, name: str, cases: OracleCases | None, budget: int, total: int
) -> TargetSpec | None:
    """fn as a Spec, or None when it cannot serve as one: too slow, not
    repeatable, changes its arguments, or too little to compare."""
    n_args = required_arity(fn)
    if cases is None or n_args is None:
        return None

    results = _run_oracle(fn, cases.args, budget, total)
    if results is None:
        return None

    # the control: fn against itself. A counter or a random choice fails here
    first, second = results[: len(cases.args)], results[len(cases.args) :]
    if first != second:
        return None

    kept = [(args, got[1]) for args, got in zip(cases.args, first, strict=True) if got[0] == "ok"]
    # an in-place function's work is not in its result: [3, 1] left as [1, 3]
    if any(after != repr(args) for args, (_, after) in kept):
        return None

    # a constant answer (None, say) says nothing about how it is computed
    answers = {result for _, (result, _) in kept}
    if len(kept) < MIN_ORACLE_CASES or len(answers) < 2:
        return None
    return TargetSpec(name, n_args, kept, budget, len(first) - len(kept))
