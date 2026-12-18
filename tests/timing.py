"""Timing for tests that assert a replacement is faster than its reference.

Rule 33's method: interleaved min of N. One sample each loses to a GC pause
or a runner hiccup (CI 3.13 timed partition_labels' fast side at 17.8 ms
against the slow side's 9.5 ms; min of 5 here: 7.8 against 14.4).
"""

from __future__ import annotations

import time
from collections.abc import Callable
from typing import Any

TIME_REPEATS = 3  # rounds per race: each side's best of 3


def race(
    slow: Callable[[], Any], fast: Callable[[], Any], repeats: int = TIME_REPEATS
) -> tuple[Any, Any, float, float]:
    """(slow result, fast result, best slow seconds, best fast seconds).

    Each round calls slow() then fast(), so drift hits both sides alike; the
    results are the first round's. Example:
        expected, got, t_slow, t_fast = race(lambda: slow(xs), lambda: fast(xs))
    """
    if repeats < 1:
        raise ValueError(f"repeats must be >= 1, got {repeats}")

    results: list[Any] = []
    t_slow = t_fast = float("inf")
    for _ in range(repeats):
        t0 = time.perf_counter()
        slow_out = slow()
        t_slow = min(t_slow, time.perf_counter() - t0)
        t0 = time.perf_counter()
        fast_out = fast()
        t_fast = min(t_fast, time.perf_counter() - t0)
        if not results:
            results = [slow_out, fast_out]
    return results[0], results[1], t_slow, t_fast
