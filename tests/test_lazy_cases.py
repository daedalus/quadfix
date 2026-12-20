"""Tests for lazy spec cases: Spec.iter_cases runs each oracle on first need,
so identify() pays only up to a spec's first mismatch, never for its whole
case set; cases() keeps its values and order."""

from __future__ import annotations

import itertools

import quadfix.acl as acl
from quadfix.specs import Spec

EXHAUSTIVE = [([i, i + 1],) for i in range(6)]


def _random_cases(rng):
    return [([rng.randint(-9, 9) for _ in range(3)],) for _ in range(5)]


class CountingOracle:
    """sum(a), counting calls; it also mutates its argument, which a stored
    case must never see (cases are copied before the oracle runs)."""

    def __init__(self):
        self.calls = 0

    def __call__(self, a):
        self.calls += 1
        total = sum(a)
        a.append(0)
        return total


def _spec(oracle) -> Spec:
    return Spec("t_sum", 1, "sum", oracle, lambda: EXHAUSTIVE, _random_cases, None)


def _by_hand() -> list:
    # derived independently of Spec (rule 27): the same seed, plain sum
    import random

    rng = random.Random(1234)
    return [(a, sum(a[0])) for a in EXHAUSTIVE + _random_cases(rng)]


def test_iter_cases_matches_cases():
    # control first (rule 19): the eager form against the hand derivation
    ex, rd = _spec(CountingOracle()).cases()
    assert ex + rd == _by_hand()

    assert list(_spec(CountingOracle()).iter_cases()) == _by_hand()


def test_iter_cases_runs_the_oracle_on_first_need():
    # falsification: an eager iter_cases would call the oracle on every case
    oracle = CountingOracle()
    first = next(_spec(oracle).iter_cases())
    assert first == _by_hand()[0]
    assert oracle.calls == 1


def test_iter_cases_interleaved_and_abandoned():
    # adversarial: two iterators interleaved, both abandoned, then cases():
    # each oracle runs once per case, values and order unchanged, args unmutated
    oracle = CountingOracle()
    spec = _spec(oracle)
    a, b = spec.iter_cases(), spec.iter_cases()
    got_a = [next(a), next(a), next(a)]
    got_b = [next(b)]
    assert got_a == _by_hand()[:3]
    assert got_b == _by_hand()[:1]
    assert oracle.calls == 3

    ex, rd = spec.cases()
    assert ex + rd == _by_hand()
    assert oracle.calls == len(_by_hand())
    assert list(spec.iter_cases()) == _by_hand()
    assert oracle.calls == len(_by_hand())


def test_iter_cases_recomputes_after_reset():
    # clearing _cases (test_regression_identify_without_numpy) reruns the oracles
    oracle = CountingOracle()
    spec = _spec(oracle)
    spec.cases()
    spec._cases = None
    assert list(spec.iter_cases()) == _by_hand()
    assert oracle.calls == 2 * len(_by_hand())


def test_identify_leaves_unmatched_specs_partly_computed(monkeypatch):
    # wiring: a function that matches nothing stops at each spec's first
    # mismatch, so some spec ends with neither cases nor all its oracles run
    for spec in acl.SPECS.values():
        monkeypatch.setattr(spec, "_cases", None)
        monkeypatch.setattr(spec, "_partial", None)
    fn = acl.load("def f(a):\n    return object()\n", "test:unmatched")
    assert acl.identify(fn, 100_000)[0] is None

    partial = [s for s in acl.SPECS.values() if s._partial is not None]
    assert partial
    for spec in partial:
        args, done = _progress(spec)
        assert len(done) < len(args), spec.name


def _progress(spec) -> tuple[list, list]:
    """All of a spec's case args, and the cases computed so far."""
    args, done = spec._partial
    return list(itertools.chain(*args)), list(itertools.chain(*done))
