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

import functools
import random
from collections.abc import Callable, Sequence

from .corpus import static_opts
from .mutators import apply_edits

RegressionCheck = Callable[[], "str | None"]
SMALL_LEN, LARGE_LEN = 40, 80  # list sizes that tell a fixed-size slice from a linear one
INPUT_LENGTHS = range(0, 7)
DEQUE_IMPORT = "from collections import deque\n"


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
    # tab indentation (test_regression_counting_while_tab_indent_compiles)
    return src.replace("    ", "\t") if rng.random() < TAB_SHARE else src


def _counting_args(n: int, k: int) -> tuple:
    return n, k, iter([k + 1, 100]), [5, 6, 7]  # a fresh iterator per call


def counting_while(rng: random.Random) -> RegressionCheck:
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


# ── fixed-size slices (tests/test_acl.py slice_bounds_*, repeated_sign_slice) ─


def _signed(rng: random.Random, value: int) -> str:
    """`3`, `-3`, `--3`, `-+-3`: repeated unary signs spelling the same value."""
    signs = "".join(rng.choice("+-") for _ in range(rng.randint(0, 3)))
    neg = signs.count("-") % 2 == 1
    lead = "-" if (value < 0) != neg else ""
    return f"{lead}{signs}{abs(value)}" if lead or signs else str(value)


def slice_bounds(rng: random.Random) -> RegressionCheck:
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


REGRESSION_MUTATORS: dict[str, Callable[[random.Random], RegressionCheck]] = {
    "counting_while": counting_while,
    "queue_list": queue_list,
    "slice_bounds": slice_bounds,
    "amortized_refill": amortized_refill,
    "spaced_aggregate": spaced_aggregate,
    "deep_nesting": deep_nesting,
}


def run_regression(name: str, case_seed: int) -> str | None:
    """Rebuild one regression case from its seed and run its oracle."""
    return REGRESSION_MUTATORS[name](random.Random(case_seed))()
