"""CEGIS: counterexample-guided synthesis over program sketches."""

from __future__ import annotations

import itertools
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass

from .common import arity, load
from .specs import Counterexample, Spec


@dataclass
class Sketch:
    name: str
    holes: dict
    template: Callable[[dict], str]

    def space(self):
        keys = list(self.holes)
        for combo in itertools.product(*(self.holes[k] for k in keys)):
            yield dict(zip(keys, combo))


def frontier_template(h: dict) -> str:
    """Frontier sketch: keep a deque of candidate indices, drop dominated ones,
    optionally expire indices that left a window, emit something per step."""
    window = h["window"]
    emit = {
        "back_index": "q[-1] if q else -1",
        "front_index": "q[0] if q else -1",
        "back_value": "a[q[-1]] if q else None",
        "front_value": "a[q[0]] if q else None",
    }[h["emit"]]
    emit_stmt = (
        ["        if i >= k - 1:", f"            out.append({emit})"]
        if window
        else [f"        out.append({emit})"]
    )
    lines = [
        f"def synth({'a, k' if window else 'a'}):",
        "    q = deque()",
        "    out = []",
        "    for i, x in enumerate(a):",
    ]
    if window:
        lines += ["        while q and q[0] <= i - k:", "            q.popleft()"]
    lines += [f"        while q and a[q[-1]] {h['pop']} x:", "            q.pop()"]
    if h["when"] == "before":
        lines += emit_stmt
    lines.append("        q.append(i)")
    if h["when"] == "after":
        lines += emit_stmt
    lines.append("    return out")
    return "\n".join(lines) + "\n"


def resolve_template(h: dict) -> str:
    """Resolve-on-pop sketch: when an element is popped, compute a value for the
    interval it dominated, then aggregate with max."""
    return (
        "\n".join(
            [
                "def synth(h):",
                "    st = []",
                "    best = 0",
                "    n = len(h)",
                "    for i in range(n + 1):",
                f"        cur = h[i] if i < n else {h['sentinel']}",
                f"        while st and h[st[-1]] {h['pop']} cur:",
                "            j = st.pop()",
                "            left = st[-1] if st else -1",
                f"            best = max(best, h[j] * ({h['width']}))",
                "        st.append(i)",
                "    return best",
            ]
        )
        + "\n"
    )


SKETCHES = [
    Sketch(
        "frontier",
        {
            "window": [False, True],
            "pop": ["<", "<=", ">", ">="],
            "when": ["before", "after"],
            "emit": ["back_index", "front_index", "back_value", "front_value"],
        },
        frontier_template,
    ),
    Sketch(
        "resolve",
        {
            "sentinel": ["0", "-1", "float('inf')"],
            "pop": ["<", "<=", ">", ">="],
            "width": ["i - left - 1", "i - left", "i - j", "j - left"],
        },
        resolve_template,
    ),
]


@dataclass
class Solution:
    sketch: str
    holes: dict
    src: str
    fn: Callable
    checked: int


@dataclass
class CegisResult:
    spec: str
    stats: Counter
    trace: list  # (sketch, holes, counterexample) for every new cex
    solutions: list


def cegis(spec: Spec, sketches: list[Sketch]) -> CegisResult:
    counterexamples: list[Counterexample] = []
    trace = []
    solutions = []
    stats = Counter()
    for sketch in sketches:
        for holes in sketch.space():
            stats["candidates"] += 1
            src = sketch.template(holes)
            fn = load(src, f"synth:{spec.name}:{stats['candidates']}")
            if arity(fn) != spec.arity:
                stats["pruned by type (arity)"] += 1
                continue
            # Inductive step: the candidate must agree with every counterexample
            # found so far. This is cheap and rejects most of the space.
            if not all(spec.agrees(fn, cex) for cex in counterexamples):
                stats["pruned by known counterexamples"] += 1
                continue
            # Verification step: bounded-exhaustive, then random inputs.
            stats["verifier calls"] += 1
            cex, checked = spec.verify(fn)
            if cex is None:
                solutions.append(Solution(sketch.name, holes, src, fn, checked))
            else:
                counterexamples.append(cex)
                trace.append((sketch.name, holes, cex))
    stats["counterexamples learned"] = len(counterexamples)
    stats["solutions"] = len(solutions)
    return CegisResult(spec.name, stats, trace, solutions)
