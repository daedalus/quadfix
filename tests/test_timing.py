"""tests/timing.py: race(), the interleaved min-of-N used by every
"replacement is faster" test (Rule 33). One sample each lost to a runner
hiccup on CI (partition_labels, PR 45)."""

from __future__ import annotations

import time

import pytest
from timing import race

TICK = 0.01  # seconds: far above timer resolution, far below the test timeout


def _sleeper(durations):
    """A callable that sleeps the next scripted duration and returns its call index."""
    calls = iter(enumerate(durations))

    def call():
        i, seconds = next(calls)
        time.sleep(seconds)
        return i

    return call


def test_control_same_callable_both_sides():
    # control: identical work on both sides yields results and two non-negative times
    expected, got, t_slow, t_fast = race(lambda: 7, lambda: 7)
    assert (expected, got) == (7, 7)
    assert t_slow >= 0 and t_fast >= 0


def test_results_come_from_the_first_round():
    expected, got, _t_slow, _t_fast = race(_sleeper([0] * 3), _sleeper([0] * 3))
    assert (expected, got) == (0, 0)


def test_falsification_slower_side_is_slower():
    # the check must be able to fail: swap the sides and the order flips
    _, _, t_slow, t_fast = race(_sleeper([TICK] * 3), _sleeper([0] * 3))
    assert t_fast < t_slow
    _, _, t_slow, t_fast = race(_sleeper([0] * 3), _sleeper([TICK] * 3))
    assert not t_fast < t_slow


def test_adversarial_one_hiccup_is_discarded():
    # the fast side stalls once (5 ticks); a single sample would call it slower
    _, _, t_slow, t_fast = race(_sleeper([TICK] * 3), _sleeper([5 * TICK, 0, 0]))
    assert t_fast < t_slow


def test_rounds_interleave():
    order = []
    race(lambda: order.append("slow"), lambda: order.append("fast"), repeats=2)
    assert order == ["slow", "fast", "slow", "fast"]


@pytest.mark.parametrize("repeats", [0, -1])
def test_no_rounds_is_an_error(repeats):
    with pytest.raises(ValueError):
        race(lambda: 0, lambda: 0, repeats=repeats)
