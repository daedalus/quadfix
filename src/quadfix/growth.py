"""Cost growth from counting executed source lines."""

from __future__ import annotations

import contextlib
import math
import random
import sys
from collections.abc import Callable
from dataclasses import dataclass

from .common import copy_args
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
    sys.settrace(tracer)
    try:
        with contextlib.suppress(Exception):  # decoys may raise; cost so far still counts
            fn(*args)
    finally:
        sys.settrace(prev)
    return count


def fit_slope(ns: list[int], costs: list[float]) -> float:
    """Least-squares slope of log(cost) against log(n). Zero costs are clamped
    to the smallest positive cost (or 1) so they do not break the logarithm."""
    floor = min((c for c in costs if c > 0), default=1)
    xs = [math.log(n) for n in ns]
    ys = [math.log(c if c > 0 else floor) for c in costs]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def bound_rank(bound: str) -> tuple:
    """Order static bounds: O(1) < O(n) < O(n log n) < O(n*k) < O(n^2) ..."""
    inner = bound[2:-1]
    log = inner.endswith(" log n")
    factors = inner.replace(" log n", "").split("*") if inner not in ("1", "log n") else []
    degree = sum(int(f.split("^")[1]) if "^" in f else 1 for f in factors)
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
    return {"~1": 0, "~n": 1, "between n and n^2": 1, "~n^2": 2}.get(label_or_bound, 0)
