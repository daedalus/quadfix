#!/usr/bin/env python3
"""Spec-coverage stage of the quadfix tree-analysis pipeline.

Run every non-decoy [[impl]] on its spec's cases, then on the spec's worst-case
inputs, and record which of its lines run:

  missed   lines no spec case runs (often the slow fallback for odd input types)
  hot      lines the worst-case inputs run but no spec case does: code that runs
           on large input and that the spec verifier never checks, e.g. a fast
           path gated by `n >= 40` behind cases of at most 7 items

Executes the impls (like the demo); every worst-case call stops after
LINE_BUDGET traced lines. Pure Python: no numpy.

Usage:
    python3 coverage.py [--repo REPO] [--out DIR]
"""

from __future__ import annotations

import argparse
import contextlib
import json
import random
import sys
import tempfile
import types
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"
WORST_SIZES = (64, 256, 1024)  # above every library cutoff that its spec can reach
LINE_BUDGET = 20_000  # traced lines per worst-case call: a fast path runs within its first few
TOOL_NAME = "quadfix-coverage"  # sys.monitoring tool registered while spec cases run
SEED = 0


class OverBudget(BaseException):
    """Stops a traced call; BaseException so an impl's `except Exception` lets it pass."""


def code_lines(code: types.CodeType) -> set[int]:
    """Every line of code and its nested functions, the def line excluded."""
    lines = {line for _start, _end, line in code.co_lines() if line is not None}
    for const in code.co_consts:
        if isinstance(const, types.CodeType):
            lines |= code_lines(const)
    return lines - {code.co_firstlineno}


class LineTracer:
    """Lines run in frames of one compiled impl, up to a budget per call."""

    def __init__(self, filename: str, budget: int | None):
        self.filename = filename
        self.budget = budget
        self.hit: set[int] = set()
        self.left = 0

    def _trace(self, frame, event, _arg):
        if frame.f_code.co_filename != self.filename:
            return None
        if event == "line":
            self.hit.add(frame.f_lineno)
            self.left -= 1
            if self.left < 0:
                raise OverBudget
        return self._trace

    def run(self, fn, args_list) -> set[int]:
        # one budget per call; an impl's own exception is behaviour, not a failure here
        from quadfix.common import copy_args

        self.hit = set()
        for args in args_list:
            self.left = self.budget if self.budget is not None else float("inf")
            sys.settrace(self._trace)
            try:
                # the lines it ran before raising or running out are recorded
                with contextlib.suppress(Exception, OverBudget):
                    fn(*copy_args(args))
            finally:
                sys.settrace(None)
        return self.hit


def cased_lines(fn, args_list) -> set[int]:
    """Lines fn runs on the spec cases. On Python 3.12+ each line reports once
    (sys.monitoring, then DISABLE), so cases run at full speed after the first
    visit; before 3.12 the unbudgeted settrace tracer does it."""
    monitoring = getattr(sys, "monitoring", None)
    if monitoring is None:
        return LineTracer(fn.__code__.co_filename, None).run(fn, args_list)

    from quadfix.common import copy_args

    filename, hit = fn.__code__.co_filename, set()
    tool = monitoring.PROFILER_ID

    def on_line(code, line):
        if code.co_filename == filename:
            hit.add(line)
        return monitoring.DISABLE

    monitoring.use_tool_id(tool, TOOL_NAME)
    monitoring.register_callback(tool, monitoring.events.LINE, on_line)
    monitoring.set_events(tool, monitoring.events.LINE)
    try:
        for args in args_list:
            # an impl's exception is behaviour; its lines are recorded
            with contextlib.suppress(Exception):
                fn(*copy_args(args))
    finally:
        monitoring.set_events(tool, 0)
        monitoring.register_callback(tool, monitoring.events.LINE, None)
        monitoring.free_tool_id(tool)
        monitoring.restart_events()
    return hit


def impl_coverage(name: str, src: str, spec, sizes=WORST_SIZES, budget=LINE_BUDGET) -> dict:
    """Line numbers of src: all, missed by the spec's cases, hot (worst only).
    Example: prank_fenwick before its spec had 40-item cases: hot = the Fenwick path."""
    # quadfix false positive: reports O(n^2), but `for size ... for args` walks the few worst
    # inputs per size once: linear in what spec.worst returns.
    from quadfix.common import load

    fn = load(src, f"coverage:{name}")
    lines = code_lines(fn.__code__)
    cased = cased_lines(fn, [args for args, _expected in spec.iter_cases()])

    # worst-case inputs, budgeted: a slow reference at n = 1024 would run for minutes
    rng = random.Random(SEED)
    worst = [args for size in sizes for args in spec.worst(size, rng)]
    ran = LineTracer(fn.__code__.co_filename, budget).run(fn, worst)
    return {
        "lines": sorted(lines),
        "missed": sorted(lines - cased),
        "hot": sorted((ran - cased) & lines),
    }


def main() -> None:
    # quadfix false positive: reports O(n^2), but each impl's missed and hot lines are a subset
    # of its own lines: linear in the library's source.
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(Path(a.repo).resolve() / "src"))
    from quadfix.library import LIBRARY_SOURCES
    from quadfix.specs import SPECS

    rows = []
    for name, spec_name, decoy, src in LIBRARY_SOURCES:
        if decoy:
            continue
        cov = impl_coverage(name, src, SPECS[spec_name])
        text = src.split("\n")
        rows.append(
            {
                "name": name,
                "spec": spec_name,
                "lines": len(cov["lines"]),
                "missed": [[n, text[n - 1].strip()] for n in cov["missed"]],
                "hot": [[n, text[n - 1].strip()] for n in cov["hot"]],
            }
        )

    total = sum(r["lines"] for r in rows)
    missed = sum(len(r["missed"]) for r in rows)
    hot = [r for r in rows if r["hot"]]
    result = {
        "sizes": list(WORST_SIZES),
        "line_budget": LINE_BUDGET,
        "n_impls": len(rows),
        "n_lines": total,
        "n_missed": missed,
        "n_with_missed": sum(1 for r in rows if r["missed"]),
        "n_with_hot": len(hot),
        "impls": rows,
    }
    (out / "coverage.json").write_text(json.dumps(result, indent=1))
    print(f"impls {len(rows)}, lines {total}, missed by spec cases {missed}")
    print(f"impls whose worst-case inputs run unverified lines: {len(hot)}")


if __name__ == "__main__":
    main()
