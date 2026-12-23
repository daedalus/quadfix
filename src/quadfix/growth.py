"""Cost growth from counting executed source lines."""

from __future__ import annotations

import contextlib
import math
import random
import sys
from collections.abc import Callable
from dataclasses import dataclass

from .common import EXPONENTIAL_DEGREE, copy_args, factor_degree
from .specs import Spec


def line_cost(fn: Callable, args: tuple) -> int:
    """Executed lines inside ACL-compiled code. Builtins written in C (max over a
    slice, heapq) count as a single line: costs are a lower bound there."""
    count = 0

    def counter(_frame, event, _arg):
        nonlocal count
        if event == "line":
            count += 1
        return counter

    # Filter once per call, not per line: 33% less tracing time, same counts.
    def tracer(frame, event, _arg):
        return counter if frame.f_code.co_filename.startswith("<acl:") else None

    args = copy_args(args)
    prev = sys.gettrace()
    try:
        # inside the try: an alarm handled as settrace returns still restores prev
        sys.settrace(tracer)
        with contextlib.suppress(Exception):  # decoys may raise; cost so far still counts
            fn(*args)
    finally:
        sys.settrace(prev)
    return count


def fit_slope(ns: list[int], costs: list[float]) -> float:
    """Least-squares slope of log(cost) against log(n). Zero costs are clamped
    to the smallest positive cost (or 1) so they do not break the logarithm."""
    floor = min((c for c in costs if c > 0), default=1)
    # a size 0 has no logarithm: clamp it to 1 as well
    xs = [math.log(max(n, 1)) for n in ns]
    ys = [math.log(c if c > 0 else floor) for c in costs]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    spread = sum((x - mx) ** 2 for x in xs)
    if spread == 0:  # fewer than two distinct sizes: the slope is undefined
        return float("nan")
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / spread


def bound_rank(bound: str) -> tuple:
    """Order static bounds: O(1) < O(n) < O(n log n) < O(n*k) < O(n^2) ... < O(2^n)"""
    inner = bound[2:-1]
    log = inner == "log n" or inner.endswith(" log n")
    factors = inner.replace(" log n", "").split("*") if inner not in ("1", "log n") else []
    degree = sum(factor_degree(f) for f in factors)
    if log:
        degree = max(degree, 1)  # O(log n) is not O(1)
    return (degree, log)


def growth_label(slope: float) -> str:
    if slope < 0.5:
        return "~1"
    if slope < 1.25:
        return "~n"
    if slope < 1.6:
        return "between n and n^2"
    return "~n^2"


@dataclass
class Growth:
    costs: list
    slope: float

    @property
    def label(self) -> str:
        return growth_label(self.slope)


def measure_growth(fn: Callable, spec: Spec, sizes: list[int]) -> Growth:
    # quadfix false positive: reports O(n^2) for the nested comprehensions, but they run over the
    # measurement sizes and the worst-case inputs each size yields, both small fixed lists, not over
    # the analysed program's input.
    costs = [max(line_cost(fn, args) for args in spec.worst(n, random.Random(n))) for n in sizes]
    return Growth(costs, fit_slope(sizes, costs))


def degree(label_or_bound: str) -> int:
    if label_or_bound.startswith("O("):
        return bound_rank(label_or_bound)[0]
    # between n and n^2 may be as steep as n^1.59: round up, never under-report
    return {"~1": 0, "~n": 1, "between n and n^2": 2, "~n^2": 2}.get(label_or_bound, 0)


def is_exponential(label_or_bound: str) -> bool:
    return degree(label_or_bound) >= EXPONENTIAL_DEGREE


def hides_work(bound: str, label: str) -> bool:
    """Does the static bound exceed the measured growth, so that timing may show more?
    Measured labels stop at ~n^2: an exponential bound says nothing beyond it."""
    if is_exponential(bound):
        return degree(label) < degree("~n^2")
    return degree(bound) > degree(label)
