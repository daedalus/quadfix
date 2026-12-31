"""Regression mutators: past bugs regenerated with random parameters.

Each past bug becomes a targeted mutator that regenerates the bug's triggering
shape with random parameters, paired with an oracle. Mechanical rewrites are
checked differentially (the rewritten function must return what the original
returns on the same inputs); static verdicts against a fact computed
independently of quadfix (a slice's length on two list sizes) or
metamorphically (spacing must not change advice).

A mutator is ``fn(rng) -> check`` where ``check() -> str | None`` returns a
problem description. Cases are rebuilt from (mutator, case_seed), so a saved
reproducer is just that pair.
"""

from __future__ import annotations

import copy
import functools
import importlib.util
import itertools
import os
import random
import re
import stat
import string
import subprocess  # noqa: S404 - runs the repo's own ratchet script
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path

from .corpus import static_opts
from .mutators import _check_edit_ranges, apply_edits

RegressionCheck = Callable[[], "str | None"]
SMALL_LEN, LARGE_LEN = 40, 80  # list sizes that tell a fixed-size slice from a linear one
INPUT_LENGTHS = range(0, 7)
DEQUE_IMPORT = "from collections import deque\nfrom itertools import accumulate\n"


def _edits(src: str, pattern: str) -> list:
    from quadfix.air import ts_function, ts_parse
    from quadfix.mechanical import mechanical_edits

    return [e for e in mechanical_edits(ts_function(ts_parse(src))) if e.pattern == pattern]


def _outcome(fn: Callable, args: tuple) -> tuple[str, object]:
    """What a call does: its value, or the type of what it raised."""
    try:
        return "ok", fn(*args)
    except Exception as exc:  # noqa: BLE001 - the raised type is the outcome
        return "raise", type(exc).__name__


def _compile_fn(src: str, name: str) -> Callable:
    scope: dict = {}
    exec(compile(DEQUE_IMPORT + src, "<regress>", "exec"), scope)  # noqa: S102 - generated here
    return scope[name]


def _differential(
    src: str, pattern: str, name: str, inputs: Sequence[Callable[[], tuple]]
) -> str | None:
    """Oracle: applying the mechanical edits does not change any call's outcome.
    Inputs are factories, so iterators are fresh for each side."""
    edits = _edits(src, pattern)
    if not edits:
        return None
    problem = _check_edit_ranges(edits, len(src.encode()))
    if problem:
        return f"{problem}\n{src}"
    rewritten = apply_edits(src, edits)
    try:
        old_fn, new_fn = _compile_fn(src, name), _compile_fn(rewritten, name)
    except SyntaxError as exc:
        return f"{pattern} rewrite does not compile: {exc}\n{rewritten}"
    for make in inputs:
        old, new = _outcome(old_fn, make()), _outcome(new_fn, make())
        if old != new:
            return f"{pattern} rewrite changed {make()!r}: {old} -> {new}\n{rewritten}"
    return None


# ── counting while -> for range (tests/test_mechanical.py counting_while_*) ──

COUNT_STARTS = ("0", "1", "-2", "k", "next(it)")
COUNT_BOUNDS = ("n", "n - 1", "len(a)")
COUNT_BODY = (
    ["total += i"],
    ["out.append(i)"],
    ["if i % 2:", "    total -= 1"],
    ["out.append(a[i % 3])"],
)
COUNT_AFTER = ("", "    total += i\n")  # i used after the loop: not dead, must not rewrite
BODY_INDENT = " " * 8
TAB_SHARE = 0.3  # cases indented with tabs
SEMICOLON_SHARE = 0.2  # init and increment ended by ` ;` (counting_while_statement_ends)
NO_RETURN_SHARE = 0.2  # the loop ends the file, with no newline


def _counting_body(rng: random.Random, step: int) -> list[str]:
    """The while body, unindented: statements, then the increment (sometimes
    sharing the last line, or skipped past by a `continue` that also steps)."""
    lines = [
        line for stmt in rng.sample(COUNT_BODY, rng.randint(0, len(COUNT_BODY))) for line in stmt
    ]
    incr = f"i += {step}"
    if rng.random() < 0.15:  # i changes in the body: the rewrite must refuse
        lines += ["if i == 3:", f"    {incr}", "    continue"]
    if lines and not lines[-1].startswith(" ") and rng.random() < 0.3:
        lines[-1] += f"; {incr}"
    else:
        lines.append(incr)
    return lines


def _counting_source(rng: random.Random) -> str:
    start, bound = rng.choice(COUNT_STARTS), rng.choice(COUNT_BOUNDS)
    cmp, step = rng.choice(("<", "<=")), rng.randint(1, 3)
    init = rng.choice(
        [f"total = 0; i = {start}", f"i = {start}\n    total = 0", f"total = 0\n    i = {start}"]
    )
    src = (
        f"def f(n, k, it, a):\n    out = []\n    {init}\n    while i {cmp} {bound}:\n"
        + "".join(f"{BODY_INDENT}{line}\n" for line in _counting_body(rng, step))
        + rng.choice(COUNT_AFTER)
        + "    return total, out\n"
    )
    if rng.random() < SEMICOLON_SHARE:
        src = re.sub(r"(?m)^( *i \+?= .*)$", r"\1 ;", src)
    if rng.random() < NO_RETURN_SHARE:  # checks the edit ranges and that it compiles
        src = src.removesuffix("\n    return total, out\n")
    # tab indentation (test_regression_counting_while_tab_indent_compiles)
    return src.replace("    ", "\t") if rng.random() < TAB_SHARE else src


def _counting_args(n: int, k: int) -> tuple:
    return n, k, iter([k + 1, 100]), [5, 6, 7]  # a fresh iterator per call


def counting_while(rng: random.Random) -> RegressionCheck:
    # quadfix false positive: reports O(n^2) for the input grid, but it is a fixed 10 x 3 grid of
    # constants.
    src = _counting_source(rng)
    inputs = [functools.partial(_counting_args, n, k) for n in range(-2, 8) for k in (-1, 0, 2)]
    return lambda: _differential(src, "counting_while", "f", inputs)


# ── list as queue -> deque (tests/test_mechanical.py queue_*) ────────────────

QUEUE_POPS = ("out.append(q.pop(0))", "out.append(q.pop())")
QUEUE_EXTRA = (
    "if q:\n            out.append(q.pop(0))",
    "if q:\n            out.append(q.pop())",
    "out.append(len(q))",
    "if q:\n            out.append(q[0])",
    "if q:\n            out.append(q[1:])",  # deque has no slicing
    "out.append(list(q))",
)
QUEUE_BEFORE = (
    "",
    "    rest = q.copy\n",
    "    q.append(0)\n",
    "    for q in [list(a)]:\n        q.pop(0)\n",
)


def _queue_source(rng: random.Random) -> str:
    # Every iteration of `while q` pops first, so the generated loop terminates.
    body = [rng.choice(QUEUE_POPS), *rng.sample(QUEUE_EXTRA, rng.randint(0, 3))]
    return (
        "def g(a):\n    q = []\n    out = []\n    for x in a:\n        q.append(x)\n"
        + rng.choice(QUEUE_BEFORE)
        + "    while q:\n"
        + "".join(f"        {stmt}\n" for stmt in body)
        + "    return out\n"
    )


def _queue_args(m: int) -> tuple:
    return (list(range(m)),)


def queue_list(rng: random.Random) -> RegressionCheck:
    src = _queue_source(rng)
    inputs = [functools.partial(_queue_args, m) for m in INPUT_LENGTHS]
    return lambda: _differential(src, "queue_list", "g", inputs)


# ── list membership -> set (tests/test_list_membership.py) ───────────────────

MEMBER_NEEDLES = ("x + 1", "k - x", "x * 3 % 7", "x", "-y", "k", "[x]", "a[0]", "x / 2")
MEMBER_BODY = (
    "out.append({t})",
    "if {t}:\n            out.append(x)",
    "if {t}:\n            n += x",
    "if {t}:\n            c += [x + 1] * (len(c) < 60)",  # c may be a or b: the list grows
    "if {t} and len(b) < 90:\n            b.append(x + 1)",  # so may b
    "if x:\n            out.append({t})",
    "if {t}:\n            break",
    "if {t}:\n            return str(x)",  # str: NaN != NaN
    "if i > 35:\n            break\n        out.append({t})",  # after the late build
)
MEMBER_ALIASES = ("[]", "a", "b", "k", "list(a)")
MEMBER_ITEMS = (
    lambda i: i,
    lambda i: -i % 5,
    lambda i: bool(i % 2),
    lambda i: i / 2,
    lambda i: [i],  # unhashable
    lambda i: float("nan") if i % 3 else i,
    lambda i: str(i),
)
MEMBER_LENGTHS = (0, 1, 15, 16, 40, 70)  # around SET_MIN and 2 * SCAN_STEPS


def _membership_source(rng: random.Random) -> str:
    test = f"{rng.choice(MEMBER_NEEDLES)} {rng.choice(('in', 'not in'))} a"
    body = [stmt.format(t=test) for stmt in rng.sample(MEMBER_BODY, rng.randint(1, 2))]
    return (
        f"def f(a, b, k):\n    out = []\n    n = 0\n    c = {rng.choice(MEMBER_ALIASES)}\n"
        f"    for i, x in enumerate({rng.choice('ab')}):\n        y = x * 2\n"
        + "".join(f"        {stmt}\n" for stmt in body)
        + "    return str((out, n, c))\n"
    )


def _membership_args(make: Callable, m: int, shared: bool, k: object) -> tuple:
    a = [make(i) for i in range(m)]
    return a, a if shared else [make(i + 1) for i in range(m + 1)], k


def list_membership(rng: random.Random) -> RegressionCheck:
    # quadfix false positive: reports O(n^2) for the input grid, but it is a fixed grid of
    # constants.
    src = _membership_source(rng)
    grid = itertools.product(MEMBER_ITEMS, MEMBER_LENGTHS, (True, False), (1, 0.5))
    inputs = [functools.partial(_membership_args, *case) for case in grid]
    return lambda: _differential(src, "list_membership", "f", inputs)


# ── growing seen list -> set alongside (tests/test_growing_membership.py) ────

SEEN_ITEMS = (
    lambda i: i,
    lambda i: -i % 5,
    lambda i: bool(i % 2),
    lambda i: i / 2,
    lambda i: [i],  # unhashable
    lambda i: float("nan") if i % 3 else i,
    lambda i: str(i),
)
SEEN_LENGTHS = (0, 1, 15, 16, 40)  # around SET_MIN


def _growing_source(rng: random.Random) -> str:
    init = rng.choice(("seen = []", "seen: list = []", "seen = list()"))
    tail = rng.choice(
        (
            "    return len(seen)\n",
            "    return str(seen)\n",
            "    return (len(seen), str(seen))\n",
        )
    )
    return (
        f"def f(xs):\n    {init}\n    for x in xs:\n"
        "        if x not in seen:\n            seen.append(x)\n" + tail
    )


def _growing_args(make: Callable, m: int) -> tuple:
    return ([make(i) for i in range(m)],)


def growing_membership(rng: random.Random) -> RegressionCheck:
    # quadfix false positive: reports O(n^2) for the input grid, but it is a fixed grid of
    # constants.
    src = _growing_source(rng)
    grid = itertools.product(SEEN_ITEMS, SEEN_LENGTHS)
    inputs = [functools.partial(_growing_args, *case) for case in grid]
    return lambda: _differential(src, "growing_membership", "f", inputs)


# ── sum(a[:i]) in a loop -> prefix sums (tests/test_prefix_sums.py) ──────────

SUM_BOUNDS = ("", "i", "i + 1", "i - 1", "j", "j + 1", "1 + j", "3", "n", "n - 1", "-1", "i + k")
SUM_RANGES = (
    "range(len(a))",
    "range(n)",
    "range(n + 1)",
    "range(1, n)",
    "range(2, n, 3)",
    "range(n - 1, -1, -1)",
    "range(len(b))",
)
SUM_INNER = (*SUM_RANGES, "range(i)", "range(i, n)", "range(i + 1, n + 1)", "range(i - 1, n)")
SUM_BODY = (
    "out.append({s})",
    "t = t + {s}",
    "if {s} > 5:\n                out.append(i)",
    "b[0] = {s}",
)
SUM_ITEMS = (
    lambda i: (-7) ** (i % 9),
    lambda i: bool(i % 3),
    lambda i: 0.1 * i,
    lambda i: 1e100 if i % 2 else 1,
    lambda i: [i],
)
SUM_LENGTHS = (0, 1, 2, 15, 16, 21)


def _prefix_sums_source(rng: random.Random) -> str:
    body = [
        stmt.format(s=f"sum(a[{rng.choice(SUM_BOUNDS)}:{rng.choice(SUM_BOUNDS)}])")
        for stmt in rng.choices(SUM_BODY, weights=(4, 4, 4, 1), k=rng.randint(1, 2))
    ]
    return (
        "def f(a, b, k):\n    out = []\n    t = 0\n    n = len(a)\n"
        f"    for i in {rng.choice(SUM_RANGES)}:\n        for j in {rng.choice(SUM_INNER)}:\n"
        + "".join(f"            {stmt}\n" for stmt in body)
        + "    return str((out, t))\n"
    )


def prefix_sums(rng: random.Random) -> RegressionCheck:
    # quadfix false positive: reports O(n^2) for the input grid, but it is a fixed grid of
    # constants.
    src = _prefix_sums_source(rng)
    grid = itertools.product(SUM_ITEMS, SUM_LENGTHS, (True, False), (1,))
    inputs = [functools.partial(_membership_args, *case) for case in grid]
    return lambda: _differential(src, "prefix_sums", "f", inputs)


# ── sum(a[i : i + k]) in a loop -> prefix sums (tests/test_prefix_sums.py) ───

WINDOW_LOOPS = (
    "range(n)",
    "range(n + 1)",
    "range(n - k)",
    "range(n - k + 1)",
    "range(n - k + 2)",
    "range(k, n)",
    "range(k - 1, n)",
    "range(k, n - k)",
    "range(n - k, -1, -1)",
    "range(len(b) - k + 1)",
)
WINDOW_STARTS = ("i", "i - k", "i - k + 1", "i + 1", "max(0, i - k)", "max(0, i - (k - 1))", "k")
WINDOW_ENDS = (
    "i",
    "i + 1",
    "i + k",
    "i + k + 1",
    "k + i - 1",
    "min(i + k, n)",
    "min(n, i + k + 1)",
    "i + 2",
)
# the last two read an index after its loop
WINDOW_SHAPES = (
    "    for i in {loop}:\n        out.append({s})\n",
    "    for w in range({least}, n + 1):\n        for i in {loop}:\n            out.append({s})\n",
    "    for i in range(n):\n        for w in range({least}, n - i + {past}):\n"
    "            out.append({s})\n",
    "    for w in range({least}, n + 1):\n        for i in {loop}:\n            out.append(i)\n"
    "        out.append({s})\n",
    "    for w in range({least}, n + 1):\n        out.append(k)\n"
    "    for i in {loop}:\n        out.append({s})\n",
)
WINDOW_HALVES = ("k", "k // 2", "(k // 2)", "half", "((k - 1) >> 1)", "(k - k // 2)")
WINDOW_MIXED_SHARE = 0.5  # cases with several of them
# the ends in variables: `{p}` is the indentation; the last one lags a step behind
WINDOW_NAMED = (
    "{p}lo = {lo}\n{p}hi = {hi}\n{p}out.append(sum(a[lo:hi]))",
    "{p}lo, hi = {lo}, {hi}\n{p}out.append(sum(a[lo:hi]))",
    "{p}hi = {hi}\n{p}out.append(sum(a[{lo}:hi]))",
    "{p}lo = {lo}\n{p}out.append(sum(a[lo:{hi}]))",
    "{p}hi = {hi}\n{p}out.append(sum(a[lo:hi]))\n{p}lo = {lo}",
)
WINDOW_NAMED_SHARE = 0.4
WINDOW_ITEMS = (lambda i: (-7) ** (i % 9), lambda i: 0.1 * i)
WINDOW_LENGTHS = (0, 1, 15, 17, 33, 50)
WINDOW_WIDTHS = (-1, 0, 1, 15, 16, 17, 32, 35, 40, 16.0)


def _window_sums_source(rng: random.Random) -> str:
    window = f"sum(a[{rng.choice(WINDOW_STARTS)}:{rng.choice(WINDOW_ENDS)}])"
    shape = rng.choices(WINDOW_SHAPES, weights=(6, 2, 2, 1, 1))[0]
    body = shape.format(
        s=window, loop=rng.choice(WINDOW_LOOPS), least=rng.randint(-1, 2), past=rng.randint(0, 2)
    )
    if " w in " in body:  # the width is a loop index, not the parameter
        body = re.sub(r"\bk\b", "w", body)
    else:  # `half` is k // 2, bound ahead of the loop
        width = rng.choices(WINDOW_HALVES, weights=(3, 1, 1, 1, 1, 1))[0]
        mixed = rng.random() < WINDOW_MIXED_SHARE
        body = "    half = k // 2\n" + re.sub(
            r"\bk\b", lambda _m: rng.choice(WINDOW_HALVES) if mixed else width, body
        )
    if rng.random() < WINDOW_NAMED_SHARE:
        named = rng.choice(WINDOW_NAMED)
        body = "    lo = 0\n" * (named is WINDOW_NAMED[-1]) + re.sub(
            r"( *)out\.append\(sum\(a\[(.*):(.*)\]\)\)",
            lambda m: named.format(p=m[1], lo=m[2], hi=m[3]),
            body,
        )
    return f"def f(a, b, k):\n    out = []\n    n = len(a)\n{body}    return str(out)\n"


def window_sums(rng: random.Random) -> RegressionCheck:
    # quadfix false positive: reports O(n^2) for the input grid, but it is a fixed grid of
    # constants.
    src = _window_sums_source(rng)
    grid = itertools.product(WINDOW_ITEMS, WINDOW_LENGTHS, (False,), WINDOW_WIDTHS)
    inputs = [functools.partial(_membership_args, *case) for case in grid]
    return lambda: _differential(src, "prefix_sums", "f", inputs)


# ── fixed-size slices (tests/test_acl.py slice_bounds_*, repeated_sign_slice) ─


def _signed(rng: random.Random, value: int) -> str:
    """`3`, `-3`, `--3`, `-+-3`: repeated unary signs spelling the same value."""
    signs = "".join(rng.choice("+-") for _ in range(rng.randint(0, 3)))
    neg = signs.count("-") % 2 == 1
    lead = "-" if (value < 0) != neg else ""
    return f"{lead}{signs}{abs(value)}" if lead or signs else str(value)


def slice_bounds(rng: random.Random) -> RegressionCheck:
    # quadfix false positive: reports O(n^2) for _signed inside the comprehension, but a slice has
    # three bounds with at most three signs each: constant work.
    parts = [rng.choice([None, rng.randint(-10, 10)]) for _ in range(2)]
    step = rng.choice([None, rng.choice([-3, -2, -1, 1, 2, 3])])
    text = [_signed(rng, v) if v is not None else "" for v in (*parts, step)]
    code = f"a[{text[0]}:{text[1]}" + (f":{text[2]}]" if step is not None else "]")
    sl = slice(parts[0], parts[1], step)
    # Independent fact: the slice is fixed-size when its length stops growing with the list.
    fixed = len(list(range(SMALL_LEN))[sl]) == len(list(range(LARGE_LEN))[sl])

    def check() -> str | None:
        from quadfix.air import slice_is_constant, ts_parse, ts_walk

        tree = ts_parse(f"x = {code}\n")
        node = next(n for n in ts_walk(tree.root_node) if n.type == "slice")
        if slice_is_constant(node) and not fixed:
            return f"{code} reported fixed-size, but its length grows with the list"
        return None

    return check


# ── amortized while (tests/test_acl.py amortized_while_*) ───────────────────

REFILLS = ("q.extend(q)", "q += q", "q.append(i)", "q.insert(0, i)", "q.extend([i, i])")
NEUTRAL = ("x = len(q)", "y = q[-1]", "pass", "z = 0  # q.append(i)")
POP_ONLY_BOUND = "O(n)"


def amortized_refill(rng: random.Random) -> RegressionCheck:
    refill = rng.random() < 0.5
    body = rng.sample(NEUTRAL, rng.randint(0, 2))
    if refill:
        body.insert(rng.randint(0, len(body)), rng.choice(REFILLS))
    body.insert(rng.randint(0, len(body)), "q.pop()")
    src = (
        "def f(q, n):\n    for i in range(n):\n        q.append(i)\n        while q:\n"
        + "".join(f"            {stmt}\n" for stmt in body)
        + "    return 0\n"
    )

    def check() -> str | None:
        from quadfix.air import extract_air

        bound = extract_air(src).bound
        if refill and bound == POP_ONLY_BOUND:
            return f"refilled container amortized to {bound}:\n{src}"
        if not refill and bound != POP_ONLY_BOUND:
            return f"pop-only stack not amortized ({bound}):\n{src}"
        return None

    return check


# ── nested helper cost (tests/test_bound_gaps.py nested_helper_*) ────────────

HELPER_LOOPS = {  # helper body loop -> whether it multiplies the caller's loop
    "for y in a:": True,
    "for i in range(len(a)):": True,
    "for d in range(9):": False,
    "while p[x] != x:": False,
}


def helper_cost(rng: random.Random) -> RegressionCheck:
    loop = rng.choice(sorted(HELPER_LOOPS))
    pad = "".join(f"        v{i} = {i}\n" for i in range(rng.randint(0, 3)))
    src = (
        "def f(a, p):\n    def h(x):\n" + pad + f"        {loop}\n            x = p[x]\n"
        "        return x\n    return [h(x) for x in a]\n"
    )

    def check() -> str | None:
        from quadfix.air import extract_air

        bound = extract_air(src).bound
        if (bound != "O(n)") != HELPER_LOOPS[loop]:
            return f"nested helper cost wrong ({bound}):\n{src}"
        return None

    return check


# ── accumulation by concatenation (tests/test_accumulation.py) ──────────────────

CONCATS = {  # (initial value, statement) -> does each step copy the accumulator?
    ('b""', "out += t"): True,
    ('b""', "out = out + t"): True,
    ("()", "out += (t,)"): True,
    ("[]", "out = out + [t]"): True,
    ('""', "out = t + out"): True,
    ("[]", "out += [t]"): False,
    ('""', "out += t"): False,
    ("0", "out += t"): False,
}


def concat_copies(rng: random.Random) -> RegressionCheck:
    init, stmt = rng.choice(sorted(CONCATS))
    pad = "".join(f"        v{i} = {i}\n" for i in range(rng.randint(0, 3)))
    src = f"def f(a):\n    out = {init}\n    for t in a:\n{pad}        {stmt}\n    return out\n"

    def check() -> str | None:
        from quadfix.air import extract_air

        bound = extract_air(src).bound
        if (bound != "O(n)") != CONCATS[init, stmt]:
            return f"concatenation cost wrong ({bound}):\n{src}"
        return None

    return check


# ── scans in a while condition (tests/test_branching_recursion.py) ────────────────

WHILE_TESTS = {  # condition -> does each test walk the list?
    "k in b": True,
    "sum(b) > k": True,
    "b.count(k)": True,
    "k in set_b": False,
    "k < len(b)": False,
    "b[k]": False,
}


def while_scan(rng: random.Random) -> RegressionCheck:
    test = rng.choice(sorted(WHILE_TESTS))
    pad = "".join(f"        v{i} = {i}\n" for i in range(rng.randint(0, 3)))
    src = (
        "def f(a):\n    b = list(a)\n    set_b = set(a)\n    k = 0\n"
        f"    while {test}:\n{pad}        k += 1\n    return k\n"
    )

    def check() -> str | None:
        from quadfix.air import extract_air
        from quadfix.growth import degree

        bound = extract_air(src).bound
        if (degree(bound) > 1) != WHILE_TESTS[test]:
            return f"while condition cost wrong ({bound}):\n{src}"
        return None

    return check


# ── aggregate spacing (tests/test_acl.py spaced_aggregate_gets_aggregate_advice) ─

AGGREGATES = ("max", "min", "sum", "sorted", "any", "all")
GAPS = ("", " ", "  ", "\t")


def _advice(src: str) -> tuple:
    from quadfix.analysis import analyze_program

    (fn,) = analyze_program("p.py", src, static_opts())["functions"]
    return fn["estimated_bound"], [h.split(" -> ", 1)[-1] for h in fn["hints"]]


def spaced_aggregate(rng: random.Random) -> RegressionCheck:
    agg, gap, inner = rng.choice(AGGREGATES), rng.choice(GAPS), rng.choice(("a", " a ", "a,"))
    template = "def f(a):\n    t = 0\n    for x in a:\n        t += {call}\n    return t\n"
    plain = template.format(call=f"{agg}(a)")
    spaced = template.format(call=f"{agg}{gap}({inner})")

    def check() -> str | None:
        want, got = _advice(plain), _advice(spaced)
        return None if want == got else f"`{agg}{gap}({inner})` advice {got} != {want}"

    return check


# ── deep expressions (tests/test_acl.py *_does_not_overflow) ────────────────

DEPTHS = (1_200, 4_000)  # past the default recursion limit of 1000
DEEP_SHAPES = (
    lambda d: " + ".join(["x"] * d),  # left-deep binary chain
    lambda d: "(" * d + "x" + ")" * d,  # parentheses
    lambda d: "g(" * d + "x" + ")" * d,  # nested calls
    lambda d: "x" + "[0]" * d,  # subscripts
    lambda d: "x" + ".a" * d,  # attributes
    lambda d: "not " * d + "x",  # unary
    lambda d: "x" + ".a()" * d,  # method chain (test_regression_long_method_chain_is_linear)
)


def deep_nesting(rng: random.Random) -> RegressionCheck:
    expr = rng.choice(DEEP_SHAPES)(rng.randint(*DEPTHS))
    where = rng.choice(("loop", "module"))
    if where == "loop":
        src = f"def f(a):\n    for x in a:\n        y = {expr}\n    return a\n"
    else:
        src = f"x = 1\ny = {expr}\ndef f(a):\n    for x in a:\n        pass\n    return a\n"

    def check() -> str | None:
        from quadfix.analysis import analyze_program

        report = analyze_program("p.py", src, static_opts())
        names = [fn["name"] for fn in report["functions"]]
        return None if "f" in names else f"function f lost in a deep {where} expression: {names}"

    return check


# ── `**` through directory symlinks (tests/test_globs.py recursive_glob_*) ──

GLOB_PATTERNS = ("**/*.py", "**/[a-z]*.py", "**/?*.py")
LINK_ROOT_SHARE = 0.3  # cases that name the tree through a link (followed)


def _glob_tree(rng: random.Random) -> tuple[list[int], list[tuple[int, int]], int]:
    """Directory parents (index into the dir list; 0 is the root), symlinks as
    (dir holding the link, target dir), and extra file count."""
    parents = [rng.randrange(i + 1) for i in range(rng.randint(1, 4))]
    dirs = len(parents) + 1
    links = [(rng.randrange(dirs), rng.randrange(dirs)) for _ in range(rng.randint(1, 2))]
    return parents, links, rng.randint(0, 3)


def _build_glob_tree(root: Path, parents: list[int], links: list[tuple[int, int]]) -> None:
    dirs = [root]
    for i, parent in enumerate(parents):
        dirs.append(dirs[parent] / f"d{i}")
        dirs[-1].mkdir()
    for i, d in enumerate(dirs):  # a file in every directory: each link reaches one
        (d / f"m{i}.py").write_text("x = 1\n", encoding="utf-8")
    for i, (at, target) in enumerate(links):
        (dirs[at] / f"link{i}").symlink_to(dirs[target], target_is_directory=True)


def glob_symlink(rng: random.Random) -> RegressionCheck:
    """Oracle: a recursive glob names the files the directory walk names, once each."""
    parents, links, extra = _glob_tree(rng)
    pattern, via_link = rng.choice(GLOB_PATTERNS), rng.random() < LINK_ROOT_SHARE

    def check() -> str | None:
        from quadfix.paths import expand_paths

        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp) / "real"
            real.mkdir()
            _build_glob_tree(real, parents, links)
            for i in range(extra):
                (real / f"e{i}.py").write_text("y = 2\n", encoding="utf-8")
            root = real
            if via_link:
                root = Path(tmp) / "root"
                root.symlink_to(real, target_is_directory=True)
            by_glob = expand_paths([str(root / pattern)]).paths
            by_dir = expand_paths([str(root)]).paths
        if len(by_glob) == len(set(by_glob)) and sorted(by_glob) == sorted(by_dir):
            return None
        return f"glob {pattern} ({parents=}, {links=}): {len(by_glob)} paths, walk {len(by_dir)}"

    return check


# ── file names that are not Python (tests/test_globs.py non_python_file_*) ──

PYTHON_EXTS = ("", "py", "pyw", "pyi")  # written out here, not imported: the oracle's own list
FOREIGN_EXTS = ("java", "js", "rs", "c", "php", "ts", "go", "txt")
PYTHON_NAME_SHARE = 0.3  # control cases: a Python name must still be analyzed
UPPER_SHARE = 0.5  # letters upper-cased: `.JS` is as foreign as `.js`


def _random_case(rng: random.Random, word: str) -> str:
    return "".join(ch.upper() if rng.random() < UPPER_SHARE else ch for ch in word)


def foreign_suffix(rng: random.Random) -> RegressionCheck:
    """Oracle: a file whose extension is not Python exits 2 unanalyzed, whatever it holds."""
    pool = PYTHON_EXTS if rng.random() < PYTHON_NAME_SHARE else FOREIGN_EXTS
    ext = _random_case(rng, rng.choice(pool))
    name = f"case.{ext}" if ext else "case"
    foreign = ext.lower() not in PYTHON_EXTS

    def check() -> str | None:
        import contextlib
        import io

        from quadfix.analysis import run_analyze

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / name
            path.write_text("x = 1\n", encoding="utf-8")  # valid Python: only the name decides
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                rc = run_analyze([str(path)])
        refused = rc == 2 and "not a Python file" in out.getvalue()
        if refused == foreign:
            return None
        return f"{name}: rc={rc}, expected {'refusal' if foreign else 'analysis'}"

    return check


# ── tools/scan_use_before_def.py (tests/test_scan_use_before_def.py) ────────

REPO = Path(__file__).resolve().parents[2]
SCANNER = REPO / "tools" / "scan_use_before_def.py"
RATCHET = REPO / "tools" / "lint_ratchet.sh"
FINDING = re.compile(r":(\d+) import-time load before definition: '(\w+)'")
AFTER_USE_SHARE = 0.5  # handler names loaded again at import time


@functools.cache
def _load_scanner():
    spec = importlib.util.spec_from_file_location("qf_scan_use_before_def", SCANNER)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {SCANNER}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _handler_block(rng: random.Random, name: str, late: bool, lines: list[str]) -> set:
    """Append one try/except block to `lines`; return the findings it implies."""
    star = rng.choice(("", "*"))
    etype = "LateError" if late else rng.choice(("ValueError", "Exception"))
    lines += ["try:", "    raise ValueError(1)", f"except{star} {etype} as {name}:"]
    expected = {(len(lines), etype)} if late else set()
    lines += [f"    print({name})"] * rng.randint(1, 3)  # bound inside its own handler
    return expected


def scan_except_scope(rng: random.Random) -> RegressionCheck:
    """`except ... as n` binds n for its handler only (Python deletes it after);
    except* handlers and handler types are scanned. Oracle: the exact
    (line, name) finding set."""
    lines: list[str] = []
    expected: set = set()
    names = [f"err_{i}" for i in range(rng.randint(1, 4))]
    late = rng.randrange(len(names) + 1)  # == len(names): no late-bound type
    for i, name in enumerate(names):
        expected |= _handler_block(rng, name, i == late, lines)
    for name in names:
        if rng.random() < AFTER_USE_SHARE:
            lines.append(f"print({name})")  # import time, after the handler
            expected.add((len(lines), name))
        else:
            lines += [f"def use_{name}():", f"    return {name}"]
    lines.append("LateError = ValueError")
    return _scan_check(lines, expected)


def _scan_check(lines: list[str], expected: set) -> RegressionCheck:
    """Oracle: scanning the module finds exactly the expected (line, name) set."""

    def check() -> str | None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "mod.py"
            path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            findings = _load_scanner().scan_file(path)
        found = {(int(m[1]), m[2]) for f in findings if (m := FINDING.search(f))}
        if found == expected:
            return None
        return f"scanner: expected {sorted(expected)}, got {sorted(found)}"

    return check


HEAD_TEMPLATES = ("if {}:", "while {}:", "for _x in {}:", "with {}:")
BOUND_FIRST_SHARE = 0.3  # names bound before their header: no finding


def scan_head_shadow(rng: random.Random) -> RegressionCheck:
    """A compound statement's header loads `n` before its body runs; a
    comprehension binding `n` in that body does not bind it for the header.
    Oracle: the exact (line, name) finding set."""
    lines: list[str] = []
    expected: set = set()
    for i in range(rng.randint(1, 4)):
        name = f"v_{i}"
        if rng.random() < BOUND_FIRST_SHARE:
            lines.append(f"{name} = []")
        else:
            expected.add((len(lines) + 1, name))
        lines.append(rng.choice(HEAD_TEMPLATES).format(name))
        indent = "    "
        if rng.random() < 0.5:  # the comprehension one block deeper
            lines.append(f"{indent}if True:")
            indent += "    "
        lines += [f"{indent}y = [{name} for {name} in range(2)]", "    break"]
    return _scan_check(lines, expected)


# ── tools/lint_ratchet.sh crashes (tests/test_lint_ratchet.py) ──────────────

RATCHET_FINDINGS = {
    "mypy": "src/quadfix/m.py:1: error: x  [misc]",
    "lizard": "src/quadfix/m.py:1: warning: f has 99 NLOC, 20 CCN",
}
FINDINGS_STATUS = 1
CRASH_STATUSES = (2, 255)
UV_STUB = 'cat "{report}"\nexit "$(cat "{status}")"\n'  # `uv run ... <linter>`


def _ratchet_project(root: Path, tool: str) -> Path:
    (root / ".github").mkdir()
    (root / ".github" / f"{tool}-baseline.txt").write_text("", encoding="utf-8")
    (root / "bin").mkdir()
    stub = root / "bin" / "uv"
    stub.write_text(
        "#!/bin/sh\n" + UV_STUB.format(report=root / "report", status=root / "status"),
        encoding="utf-8",
    )
    stub.chmod(stub.stat().st_mode | stat.S_IEXEC)
    return root


def _run_ratchet(root: Path, tool: str, report: str, status: int):
    (root / "report").write_text(report, encoding="utf-8")
    (root / "status").write_text(str(status), encoding="utf-8")
    env = {**os.environ, "PATH": f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}"}
    return subprocess.run(  # noqa: S603 - fixed argv, stubbed linter
        ["bash", str(RATCHET), tool], cwd=root, env=env, capture_output=True, text=True
    )


def _crash_report(rng: random.Random, status: int, tool: str) -> str:
    """Linter output for a crash: no finding when the status is the findings one."""
    junk = "".join(rng.choice(string.ascii_letters + " \n") for _ in range(80))
    report = f"Traceback (most recent call last):\n{junk}\n"
    if status != FINDINGS_STATUS and rng.random() < 0.5:
        report += RATCHET_FINDINGS[tool] + "\n"  # findings, then a crash
    return report


def ratchet_crash(rng: random.Random) -> RegressionCheck:
    """A linter crash fails the ratchet instead of passing as "no findings".
    Oracle: a clean run passes first (control); the crash fails with "crashed"."""
    tool = rng.choice(sorted(RATCHET_FINDINGS))
    status = rng.choice((FINDINGS_STATUS, rng.randint(*CRASH_STATUSES)))
    report = _crash_report(rng, status, tool)

    def check() -> str | None:
        with tempfile.TemporaryDirectory() as tmp:
            root = _ratchet_project(Path(tmp), tool)
            clean = _run_ratchet(root, tool, "", 0)
            run = _run_ratchet(root, tool, report, status)
        if clean.returncode != 0:
            return f"ratchet {tool}: clean run failed: {clean.stderr[:200]}"
        if run.returncode != 0 and "crashed" in run.stderr:
            return None
        return f"ratchet {tool}: crash (exit {status}) passed with rc={run.returncode}"

    return check


# ── nested defs under mutate (tests/test_core.py test_regression_mutate_keeps_nested_defs_distinct) ─

NESTED_DEFS = (2, 4)  # inner functions per case
NESTED_OPS = ("+", "-", "*")
NESTED_INPUTS = range(-3, 4)


def nested_defs(rng: random.Random) -> RegressionCheck:
    """Alpha-renaming keeps each nested def distinct: every def had been renamed to
    the outer function's new name, so the last one shadowed the rest.
    Oracle: the mutant returns what the original returns."""
    from quadfix.air import mutate
    from quadfix.common import load

    k = rng.randint(*NESTED_DEFS)
    defs = [
        f"    def g{i}(x):\n        return x {rng.choice(NESTED_OPS)} {rng.randint(1, 9)}\n\n"
        for i in range(k)
    ]
    order = rng.sample(range(k), k)
    call = "a"
    for i in order:
        call = f"g{i}({call})"
    src = "def f(a):\n" + "".join(defs) + f"    return {call}\n"
    mutant = mutate(src, random.Random(rng.randrange(2**32)))

    def check() -> str | None:
        want, got = load(src, "orig"), load(mutant, "mutant")
        bad = [x for x in NESTED_INPUTS if want(x) != got(x)]
        return None if not bad else f"mutation changed {src} at {bad}:\n{mutant}"

    return check


# ── a function mapped over its own parts (tests/test_recursion_cost.py MAPPED) ────

FOLDS = ("any", "all", "sum", "list", "max")


def mapped_self(rng: random.Random) -> RegressionCheck:
    """`any(map(f, x))` inside `f` was not seen as a recursion: O(1), no caveat.
    Oracle: the caveat is there exactly when the mapped function is `f` itself."""
    name = rng.choice(("f", "walk", "has_bool"))
    mapped = rng.choice((name, "str", "helper"))
    call = f"{rng.choice(FOLDS)}({rng.choice(('map', 'filter'))}({mapped}, x))"
    src = f"def {name}(x):\n    if isinstance(x, list):\n        return {call}\n    return x\n"

    def check() -> str | None:
        from quadfix.air import RECURSION_CAVEAT, extract_air

        seen = any(RECURSION_CAVEAT in u for u in extract_air(src).uncertainties)
        return None if seen == (mapped == name) else f"recursion caveat {seen} on\n{src}"

    return check


# ── a set carried down a branching recursion (tests/test_branching_recursion.py) ──


def carried_set(rng: random.Random) -> RegressionCheck:
    """`f(i + 1, used | {r})` beside `f(i + 1, used)` was O(1), not O(2^n).
    Oracle: exponential exactly when two calls run on one level."""
    forms = ("used | {r}", "{r} | used", "used ^ {r}", "used.union({r})", "{*used, r}")
    carried = rng.choice((*forms, "{**used, r: 1}", "[*used, r]", "[r] + used"))
    calls = rng.choice((1, 2))
    values = ["f(i + 1, used, a)", f"f(i + 1, {carried}, a)"][-calls:]
    body = f"    r = a[i]\n    return {' + '.join(values)}\n"
    src = f"def f(i, used, a):\n    if i == len(a):\n        return 1\n{body}"

    def check() -> str | None:
        from quadfix.air import extract_air
        from quadfix.growth import is_exponential

        seen = is_exponential(extract_air(src).bound)
        return None if seen == (calls == 2) else f"exponential {seen} on\n{src}"

    return check


# ── a helper mapped over an iterable (tests/test_mapped_calls.py) ─────────────────


def mapped_helper(rng: random.Random) -> RegressionCheck:
    """`map(helper, xs)` did not count the helper's cost: O(1).
    Oracle: the bound of the comprehension that makes the same calls."""
    calls = (  # helper's header, map's iterables, the comprehension's call and clause
        ("k", "range(k)", "range(n)", "g(k) for k in range(n)"),
        ("x, b", "b", "xs, repeat(ys)", "g(x, ys) for x in xs"),
        ("row", "row", "xs", "g(row) for row in xs"),
    )
    params, walked, items, comprehension = rng.choice(calls)
    helper = f"def g({params}):\n    for i in {walked}:\n        h(i)\n"
    if rng.random() < 0.5:  # through a second function
        helper += f"def mid({params}):\n    return g({params})\n"
        comprehension = comprehension.replace("g(", "mid(", 1)
    name = comprehension.split("(", 1)[0]
    head = f"{helper}def f(xs, ys, n):\n    return "

    def check() -> str | None:
        from quadfix.air import CallGraph, ts_parse

        def bound(body: str) -> str:
            root = ts_parse(f"{head}{body}\n").root_node
            return CallGraph(root).air(root.named_children[-1], "f").bound

        got, want = bound(f"list(map({name}, {items}))"), bound(f"[{comprehension}]")
        return None if got == want else f"map is {got}, comprehension {want}:\n{head}..."

    return check


def item_function(rng: random.Random) -> RegressionCheck:
    """`sorted(xs, key=f)` and `map(lambda x: ..., xs)` did not count f: O(1).
    Oracle: the bound of the comprehension that makes the same calls."""
    call = rng.choice(["ys.index({})", "g({}, ys)", "sum(v < {} for v in ys)", "sum({})"])
    var = rng.choice(["x", "row", "ys_item"])
    body = call.format(var)
    forms = ["sorted(xs, key={})", "max(xs, key={})", "xs.sort(key={})", "list(map({}, xs))"]
    called = rng.choice(forms).format(f"lambda {var}: {body}")
    comprehension = f"[{body} for {var} in xs]"
    if rng.random() < 0.3:  # one loop further out
        called, comprehension = f"[{called} for _ in ys]", f"[{comprehension} for _ in ys]"
    helper = "def g(x, b):\n    for i in b:\n        h(i, x)\n"

    def check() -> str | None:
        from quadfix.air import CallGraph, ts_parse

        def cost(expr: str) -> str:
            root = ts_parse(f"{helper}def f(xs, ys):\n    return {expr}\n").root_node
            return CallGraph(root).air(root.named_children[-1], "f").bound

        got, want = cost(called), cost(comprehension)
        return None if got == want else f"{called} is {got}, {comprehension} is {want}"

    return check


# ── a rewrite beside its original (tests/test_rewrite_guards.py) ──────────────────


def _rewritten_text(src: str, name: str) -> str:
    """The --rewrite output of a program, only its function `name` analysed, or the program when nothing is rewritten."""
    from quadfix.analysis import analyze_program

    with tempfile.TemporaryDirectory() as tmp:
        path, out = Path(tmp, "prog.py"), Path(tmp, "out.py")
        path.write_text(src)
        opts = static_opts()
        opts.run, opts.rewrite, opts.function = True, str(out), [name]
        opts.sizes, opts.time_sizes, opts.budget = [50, 100, 200], [250, 500, 1000], 3_000_000
        analyze_program(str(path), src, opts)
        return out.read_text() if out.exists() else src


def rewritten_container(rng: random.Random) -> RegressionCheck:
    """`two_sum(range(5), 1)` raised TypeError after --rewrite.
    Oracle: the original on the same range or tuple."""
    a, t = rng.choice(["nums", "xs"]), rng.choice(["t", "goal"])
    src = (
        f"def pair({a}, {t}):\n    for i in range(len({a})):\n"
        f"        for j in range(i + 1, len({a})):\n            if {a}[i] + {a}[j] == {t}:\n"
        "                return i, j\n    return None\n"
    )
    cases = [(range(rng.randint(2, 9)), rng.randint(1, 9)) for _ in range(4)]
    cases += [(tuple(xs), goal) for xs, goal in cases]
    return _beside_original(src, "pair", cases)


def rewritten_scalar_order(rng: random.Random) -> RegressionCheck:
    """An ncr that returns a value for r > n raised ValueError after --rewrite.
    Oracle: the original on the same n and r."""
    above = rng.choice(["0", "-1", "None"])
    src = (
        f"def choose(n, r):\n    if r > n:\n        return {above}\n    out = 1\n"
        "    for i in range(1, r + 1):\n        out = out * (n - r + i) // i\n    return out\n"
    )
    cases = [(rng.randint(0, 9), rng.randint(0, 30)) for _ in range(12)]
    return _beside_original(src, "choose", cases)


def _beside_original(
    src: str, name: str, cases: list[tuple], called: str | None = None
) -> RegressionCheck:
    """`name` is rewritten, `called` (default: name) is run and compared."""
    called = called or name

    def check() -> str | None:
        old, new = _compile_fn(src, called), _compile_fn(_rewritten_text(src, name), called)
        for args in cases:
            left, right = copy.deepcopy(args), copy.deepcopy(args)
            want, got = (_outcome(old, left), left), (_outcome(new, right), right)
            if want != got:
                return f"{name}{args} was {want}, rewritten {got}:\n{src}"
        return None

    return check


def rewritten_in_place(rng: random.Random) -> RegressionCheck:
    """An in-place sort that returns its list left the caller's list unsorted after
    --rewrite. Oracle: the original's result and what it leaves in the list."""
    # quadfix false positive: the lists are the eight fuzz cases, at most seven items each.
    first = rng.choice(["", "    a = list(a)\n", "    a = a[:]\n"])
    src = (
        f"def order(a):\n{first}    for i in range(1, len(a)):\n        j = i\n"
        "        while j > 0 and a[j - 1] > a[j]:\n"
        "            a[j - 1], a[j] = a[j], a[j - 1]\n            j -= 1\n    return a\n"
    )
    cases = [([rng.randint(-9, 9) for _ in range(n)],) for n in range(8)]
    return _beside_original(src, "order", cases)


def rewritten_extras(rng: random.Random) -> RegressionCheck:
    """--rewrite dropped a log entry, ignored an option and lost the case of a constant
    of the function's own. Oracle: the original's results, and what it logs."""
    # quadfix false positive: the lists are the few fuzz cases, at most seven items each.
    special = rng.randint(50, 99)
    first = rng.choice(
        ["LOG.append(len(a))", f"if {special} in a: return None", "if flip: return None"]
    )
    src = (
        f"LOG = []\ndef twice(a, flip=False):\n    {first}\n    for i in range(len(a)):\n"
        "        for j in range(i):\n            if a[i] == a[j]:\n"
        "                return True\n    return False\n"
    )
    src += "def logged(a, flip):\n    return twice(a, flip), len(LOG)\n"
    lists = [[rng.randint(0, 9) for _ in range(n)] for n in range(7)] + [[1, special]]
    cases = [(a, flip) for a in lists for flip in (False, True)]
    return _beside_original(src, "twice", cases, "logged")


def rewritten_twice(rng: random.Random) -> RegressionCheck:
    """A rewritten sort was rewritten again: two guards, every helper twice.
    Oracle: rewriting the output changes nothing."""
    name, op = rng.choice(["bubble", "order", "arrange"]), rng.choice([">", "<"])
    left, right = ("j", "j + 1") if op == ">" else ("j + 1", "j")
    src = (
        f"def {name}(a):\n    a = list(a)\n    for i in range(len(a)):\n"
        f"        for j in range(len(a) - 1 - i):\n            if a[{left}] {op} a[{right}]:\n"
        "                a[j], a[j + 1] = a[j + 1], a[j]\n    return a\n"
    )

    def check() -> str | None:
        once = _rewritten_text(src, name)
        return None if _rewritten_text(once, name) == once else f"rewritten twice:\n{src}"

    return check


def rewritten_clash(rng: random.Random) -> RegressionCheck:
    """A parameter named like a local of the replacement (`seen`) was overwritten, so
    the rewrite was withheld. Oracle: rewritten, with the original's results."""
    # quadfix false positive: the lists are the eight fuzz cases, at most seven items each.
    param = rng.choice(["seen", "x"])  # both bound in the `duplicate` replacement
    src = (
        f"def repeats({param}):\n    for i in range(len({param})):\n"
        f"        for j in range(i + 1, len({param})):\n"
        f"            if {param}[i] == {param}[j]:\n"
        "                return True\n    return False\n"
    )
    cases = [([rng.randint(0, 9) for _ in range(n)],) for n in range(8)]
    same = _beside_original(src, "repeats", cases)

    def check() -> str | None:
        return f"not rewritten:\n{src}" if _rewritten_text(src, "repeats") == src else same()

    return check


# Programs with a mechanical rewrite in them: the `mechanical` target mutates their text.
MECHANICAL_SOURCES: tuple[Callable[[random.Random], str], ...] = (
    _counting_source,
    _queue_source,
    _membership_source,
    _growing_source,
    _prefix_sums_source,
    _window_sums_source,
)

# These run --rewrite, about a second per case: the campaign draws the others more often.
SLOW_MUTATORS = frozenset(
    {
        "rewritten_clash",
        "rewritten_container",
        "rewritten_in_place",
        "rewritten_extras",
        "rewritten_scalar_order",
        "rewritten_twice",
    }
)
COMMON_WEIGHT = 10

REGRESSION_MUTATORS: dict[str, Callable[[random.Random], RegressionCheck]] = {
    "counting_while": counting_while,
    "queue_list": queue_list,
    "list_membership": list_membership,
    "growing_membership": growing_membership,
    "prefix_sums": prefix_sums,
    "window_sums": window_sums,
    "slice_bounds": slice_bounds,
    "amortized_refill": amortized_refill,
    "helper_cost": helper_cost,
    "concat_copies": concat_copies,
    "while_scan": while_scan,
    "spaced_aggregate": spaced_aggregate,
    "deep_nesting": deep_nesting,
    "glob_symlink": glob_symlink,
    "scan_except_scope": scan_except_scope,
    "scan_head_shadow": scan_head_shadow,
    "ratchet_crash": ratchet_crash,
    "foreign_suffix": foreign_suffix,
    "nested_defs": nested_defs,
    "carried_set": carried_set,
    "mapped_self": mapped_self,
    "mapped_helper": mapped_helper,
    "item_function": item_function,
    "rewritten_clash": rewritten_clash,
    "rewritten_container": rewritten_container,
    "rewritten_scalar_order": rewritten_scalar_order,
    "rewritten_in_place": rewritten_in_place,
    "rewritten_extras": rewritten_extras,
    "rewritten_twice": rewritten_twice,
}


def run_regression(name: str, case_seed: int) -> str | None:
    """Rebuild one regression case from its seed and run its oracle."""
    return REGRESSION_MUTATORS[name](random.Random(case_seed))()
