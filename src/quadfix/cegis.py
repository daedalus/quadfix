"""CEGIS: counterexample-guided synthesis over program sketches."""

from __future__ import annotations

import itertools
import math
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
        # quadfix false positive: hints `itertools.product`, but cegis must try
        # every filling; size() counts them by the product identity instead.
        keys = list(self.holes)
        for combo in itertools.product(*(self.holes[k] for k in keys)):
            yield dict(zip(keys, combo))

    def size(self) -> int:
        """Candidates space() yields: the product of hole sizes (1 with no holes)."""
        return math.prod(len(options) for options in self.holes.values())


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


def frontier_rtl_template(h: dict) -> str:
    """Right-to-left frontier sketch: scan from the end, pop the stack entries
    the current item dominates, answer from the top (its value or its distance),
    push. Covers the next-greater family (daily temperatures) that frontier,
    scanning left to right, cannot express. A stack needs a total order: the
    rewrite's widened check guards it against NaN."""
    return (
        "\n".join(
            [
                "def synth(a):",
                f"    out = [{h['default']}] * len(a)",
                "    stack = []",
                "    for i in range(len(a) - 1, -1, -1):",
                f"        while stack and a[stack[-1]] {h['pop']} a[i]:",
                "            stack.pop()",
                "        if stack:",
                f"            out[i] = {h['emit']}",
                "        stack.append(i)",
                "    return out",
            ]
        )
        + "\n"
    )


def divisor_sieve_template(h: dict) -> str:
    """Divisor sieve sketch: each d added to its multiples (from d, or from 2d
    when k is not its own divisor), O(n log n) for the per-k divisor scans
    (aliquot sums, divisor counts, square sums). CEGIS checks exact ints only,
    so the template carries the library's exact-int guard with the scan as
    fallback: an int subclass may redefine // and break the n // 2 bound.
    A compound add (d * d) is hoisted out of the multiples loop, as the
    library sieves do."""
    scan_hi = "k + 1" if h["self"] == "d" else "k"
    hoist = " " in h["add"]
    return (
        "\n".join(
            [
                "def synth(n):",
                "    if type(n) is not int:",
                "        out = []",
                "        for k in range(n + 1):",
                "            total = 0",
                f"            for d in range(1, {scan_hi}):",
                "                if k % d == 0:",
                f"                    total += {h['add']}",
                "            out.append(total)",
                "        return out",
                "    sums = [0] * (n + 1)",
                f"    for d in range(1, {h['bound']}):",
                *([f"        inc = {h['add']}"] if hoist else []),
                f"        for m in range({h['self']}, n + 1, d):",
                f"            sums[m] += {'inc' if hoist else h['add']}",
                "    return sums",
            ]
        )
        + "\n"
    )


def count_map_template(h: dict) -> str:
    """Count-map sketch: counts of the window's items, one in and one out per
    step, a key deleted when its count drops to `drop`, so the dict size is the
    distinct count (distinct_in_windows). The cutover (k and window count from
    16, sets below: they run in C) and the exact-int k guard are the library's,
    fixed: CEGIS cannot time a candidate."""
    return (
        "\n".join(
            [
                "def synth(a, k):",
                "    least = 16",
                "    if k.__class__ is not int or k < least or len(a) - k + 1 < least:",
                "        return [len(set(a[i : i + k])) for i in range(len(a) - k + 1)]",
                "    counts = {}",
                "    out = []",
                "    for j, x in enumerate(a):",
                "        counts[x] = counts.get(x, 0) + 1",
                "        if j >= k:",
                "            old = a[j - k]",
                "            counts[old] -= 1",
                f"            if counts[old] == {h['drop']}:",
                "                del counts[old]",
                f"        if j >= {h['lead']}:",
                f"            out.append({h['emit']})",
                "    return out",
            ]
        )
        + "\n"
    )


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


def running_template(h: dict) -> str:
    """Running-aggregate sketch: one scalar state folded over the input,
    emitted per step; the reversed direction covers suffix aggregates."""
    body = [
        "def synth(a):",
        f"    acc = {h['init']}",
        "    out = []",
        f"    for x in {'reversed(a)' if h['reverse'] else 'a'}:",
        f"        acc = {h['combine']}",
        "        out.append(acc)",
    ]
    if h["reverse"]:
        body.append("    out.reverse()")
    body.append("    return out")
    return "\n".join(body) + "\n"


def best_template(h: dict) -> str:
    """Best-so-far sketch: fold one scalar state, keep the best value seen,
    return it. Covers the Kadane / max-profit family."""
    return (
        "\n".join(
            [
                "def synth(a):",
                f"    acc = {h['init']}",
                f"    best = {h['start']}",
                "    for x in a:",
                f"        acc = {h['combine']}",
                f"        best = {h['keep']}",
                "    return best",
            ]
        )
        + "\n"
    )


def index_template(h: dict) -> str:
    """Index-state sketch: a set/dict of seen values, probed (and possibly
    answered from) before each record. Covers the seen-set / complement-dict
    family; the guarded library forms stay, because specs whose case sets
    include NaN, floats or unhashable values reject the unguarded filling."""
    probe, result = {
        "none": ("pass", "out"),
        "first_value": ("if x in seen: return x", "None"),
        "first_index": ("if x in seen: return i", "None"),
        "positions": ("if x in seen: out.append(seen[x])", "out"),
        "pairs_at_k": ("total += seen.get(x - k, 0)", "total"),
        "complement": ("if k - x in seen: return (seen[k - x], x)", "None"),
    }[h["probe"]]
    record, container = {
        "add": ("seen.add(x)", "set()"),
        "index": ("seen[x] = i", "{}"),
        "count": ("seen[x] = seen.get(x, 0) + 1", "{}"),
    }[h["record"]]
    return (
        "\n".join(
            [
                f"def synth({'a, k' if h['target'] else 'a'}):",
                f"    seen = {container}",
                "    total = 0",
                "    out = []",
                "    for i, x in enumerate(a):",
                f"        {probe}",
                f"        {record}",
                f"    return {result}",
            ]
        )
        + "\n"
    )


def two_pointer_template(h: dict) -> str:
    """Two-pointer sketch: converging ends i < j over a; the compare decides
    which end moves (i forward on one side, j back on the other, so the pair
    always converges), the best value seen is kept. Covers the max-area /
    sorted-pair family (container water) that today only exists as fixed
    library code."""
    return (
        "\n".join(
            [
                "def synth(a):",
                "    i, j = 0, len(a) - 1",
                f"    best = {h['init']}",
                "    while i < j:",
                f"        best = {h['keep']}",
                f"        if a[i] {h['cmp']} a[j]:",
                f"            {h['advance']}",
                "        else:",
                f"            {h['retreat']}",
                "    return best",
            ]
        )
        + "\n"
    )


def bitset_template(h: dict) -> str:
    """Bitset-state sketch: reachable sums as bits of one integer, folded over
    the values, the target extracted at the end. Lets CEGIS synthesize the
    subset-sum DP shape rather than only reading it from the library."""
    return (
        "\n".join(
            [
                "def synth(a, t):",
                "    if t > 1_000_000:",  # a set of sums: one bit each overflows at 10**20
                "        sums = {0}",
                "        for x in a:",
                "            if x >= 0:",
                "                sums |= {s + x for s in sums if s + x <= t}",
                "        return t in sums",
                "    bits = 1",
                "    for x in a:",
                "        if 0 <= x <= t:",  # a larger item fits no subset, and its shift overflows
                f"            bits = (bits | (bits << {h['shift']})) & {h['mask']}",
                f"    return (bits {h['extract']}) & 1 == 1",
            ]
        )
        + "\n"
    )


def merge_scan_template(h: dict) -> str:
    """Merge-scan sketch: two cursors over sorted inputs, pick the smaller
    side per step, drain the rest at the end. Covers the merge family
    (merge_two_sorted_lists) that today only exists as fixed library code."""
    return (
        "\n".join(
            [
                "def synth(a, b):",
                "    i = j = 0",
                "    out = []",
                "    while i < len(a) and j < len(b):",
                f"        if a[i] {h['cmp']} b[j]:",
                f"            out.append({h['take_a']})",
                "            i += 1",
                "        else:",
                f"            out.append({h['take_b']})",
                "            j += 1",
                f"    out.extend({h['drain_a']})",
                f"    out.extend({h['drain_b']})",
                "    return out",
            ]
        )
        + "\n"
    )


def hoist_template(h: dict) -> str:
    """Hoist sketch: take a whole-list aggregate once, then map every element
    against it. Covers the rescan family (`x - min(a)` per element) that today
    only exists as fixed library code. The guard returns [] before the
    aggregate where it raises on [] (min([]) does, sum([]) does not); unguarded
    comes first, as the guard costs ~4% on one-element lists."""
    guard = ["    if not a:", "        return []"] if h["guard"] else []
    return (
        "\n".join(
            [
                "def synth(a):",
                *guard,
                f"    agg = {h['aggregate']}",
                f"    return [{h['combine']} for x in a]",
            ]
        )
        + "\n"
    )


def best_minmax_template(h: dict) -> str:
    """Two-accumulator best sketch: carry the largest and the smallest value of
    runs ending here, keep the best seen. A negative factor swaps the extremes,
    which one accumulator (best) cannot express. Covers max_product, which
    today only exists as fixed library code."""
    return (
        "\n".join(
            [
                "def synth(a):",
                f"    hi = lo = {h['init']}",
                f"    best = {h['start']}",
                "    for x in a:",
                f"        ends = ({h['ends']})",
                "        hi, lo = max(ends), min(ends)",
                f"        best = {h['keep']}",
                "    return best",
            ]
        )
        + "\n"
    )


def prefix_dict_template(h: dict) -> str:
    """Prefix-dict sketch: fold a running total, count the earlier prefixes
    that complete a run to the target (prefix_j - prefix_i == k), then record
    this prefix. The {0: 1} seed is the empty prefix: runs starting at index 0.
    Covers the subarray-count family (subarray_sum_k) that today only exists as
    fixed library code."""
    return (
        "\n".join(
            [
                "def synth(a, k):",
                f"    seen = {h['seed']}",
                "    total = 0",
                "    count = 0",
                "    for x in a:",
                f"        total = {h['step']}",
                f"        count += seen.get({h['probe']}, 0)",
                "        seen[total] = seen.get(total, 0) + 1",
                "    return count",
            ]
        )
        + "\n"
    )


# eliminate hole -> how a zero pivot is met: search a lower row (a swap flips the
# sign), or give up as singular
ELIMINATE_PIVOTS = {
    "search": [
        "        p = next((i for i in range(k, n) if M[i][k]), None)",
        "        if p is None:",
        "            return {none}",
        "        if p != k:",
        "            M[k], M[p] = M[p], M[k]",
        "            sign = -sign",
    ],
    "first": ["        if not M[k][k]:", "            return {none}"],
}
# eliminate hole -> (parameters, extra column, singular result, result)
ELIMINATE_OUTPUTS = {
    "sign * det": ("a", "", "0", "sign * M[n - 1][n - 1] if n else 1"),
    "det": ("a", "", "0", "M[n - 1][n - 1] if n else 1"),
    "solve": ("a, b", " + [b[i]]", "None", "[Fraction(M[i][n], M[i][i]) for i in range(n)]"),
}


def eliminate_template(h: dict) -> str:
    """Elimination sketch: fraction-free Gauss-Jordan over exact ints (every
    division by the previous pivot is exact; finished rows rescaled), so the last
    pivot is det A and M[i][n] / M[i][i] is x[i]. Holes: the zero-pivot policy and
    what is read off. Covers determinant and linear_solve, the O(d!) Leibniz and
    Cramer forms."""
    params, extra, none, result = ELIMINATE_OUTPUTS[h["out"]]
    pivot = [line.format(none=none) for line in ELIMINATE_PIVOTS[h["pivot"]]]
    lines = [
        f"def synth({params}):",
        "    from fractions import Fraction",
        "",
        "    n = len(a)",
        f"    M = [list(row){extra} for i, row in enumerate(a)]",
        "    sign = prev = 1",
        "    for k in range(n):",
        *pivot,
        "        Mk = M[k]",
        "        pk = Mk[k]",
        "        for i in range(n):",
        "            if i == k:",
        "                continue",
        "            Mi = M[i]",
        "            f = Mi[k]",
        "            for j in range(k + 1, len(Mk)):",
        "                Mi[j] = (Mi[j] * pk - f * Mk[j]) // prev",
        "            Mi[k] = 0",
        "            if i < k:",
        "                Mi[i] = Mi[i] * pk // prev",
        "        prev = pk",
        f"    return {result}",
    ]
    return "\n".join(lines) + "\n"


# thomas hole -> the forward sweep and back substitution of one operation order
THOMAS_ORDERS = {
    # the dense elimination's own operations: m = a / p, p = b - m c, r = r - m r
    "dense": (
        [
            "    for i in range(n - 1):",
            "        m = a[i + 1] / p[i]",
            "        p[i + 1] = b[i + 1] - m * c[i]",
            "        r[i + 1] = r[i + 1] - m * r[i]",
        ],
        "(r[i] - c[i] * x[i + 1] if i < n - 1 else r[i]) / {pivot}",
    ),
    # the textbook c' = c / p, d' = (d - a d') / p: exact in reals, other roundings
    "textbook": (
        [
            "    for i in range(n):",
            "        den = b[i] - (a[i] * p[i - 1] if i else 0)",
            "        p[i] = c[i] / den if i < n - 1 else 0",
            "        r[i] = (d[i] - (a[i] * r[i - 1] if i else 0)) / den",
        ],
        "r[i] - (p[i] * x[i + 1] if i < n - 1 else 0)",
    ),
}


def thomas_template(h: dict) -> str:
    """Thomas sketch: one forward sweep down the bands, one back substitution.
    Holes: the operation order (the result is a float, so the order is part of the
    answer) and the divisor of the dense order's back substitution: the updated
    pivot p[i] or the untouched diagonal b[i].
    Covers tridiagonal_solve, the O(d^3) dense elimination of a tridiagonal matrix."""
    forward, back = THOMAS_ORDERS[h["order"]]
    lines = [
        "def synth(a, b, c, d):",
        "    n = len(d)",
        "    p = list(b)",
        "    r = list(d)",
        *forward,
        "    x = [0] * n",
        "    for i in reversed(range(n)):",
        f"        x[i] = {back.format(pivot=h['pivot'])}",
        "    return x",
    ]
    return "\n".join(lines) + "\n"


def band_sweep_template(h: dict) -> str:
    """Band sweep sketch: scan the bandwidths p (below the diagonal) and q (above),
    then the dense elimination without pivoting restricted to rows i + 1..i + rows
    and columns i..i + cols. Covers banded_solve, the O(d^3) dense elimination of a
    banded matrix; the fill stays inside p and q only."""
    rows, cols = h["rows"], h["cols"]
    lines = [
        "def synth(A, d):",
        "    n = len(A)",
        "    p = q = 0",
        "    for i, row in enumerate(A):",
        "        for j, v in enumerate(row):",
        "            if v:",
        "                p = max(p, i - j)",
        "                q = max(q, j - i)",
        "    M = [list(row) for row in A]",
        "    r = list(d)",
        "    for i in range(n):",
        f"        for k in range(i + 1, min(i + {rows} + 1, n)):",
        "            f = M[k][i] / M[i][i]",
        f"            for j in range(i, min(i + {cols} + 1, n)):",
        "                M[k][j] -= f * M[i][j]",
        "            r[k] -= f * r[i]",
        "    x = [0] * n",
        "    for i in reversed(range(n)):",
        "        s = r[i]",
        f"        for j in range(i + 1, min(i + {cols} + 1, n)):",
        "            s -= M[i][j] * x[j]",
        "        x[i] = s / M[i][i]",
        "    return x",
    ]
    return "\n".join(lines) + "\n"


# set_filter hole -> the kept-item condition against the set; none tests only `xs`
SET_TESTS = {"none": [], "in": ["x in _members"], "not in": ["x not in _members"]}


def set_filter_template(h: dict) -> str:
    """Set-then-filter sketch: build a set of `ys` once, keep the items of `xs`
    that pass the membership test, optionally first occurrences only. Covers the
    membership family (unique, filter_in) that today only exists as fixed
    library code. Unhashable items raise TypeError: the fallback redoes the
    pass with list membership, so one-shot iterators are listed first."""
    two = h["test"] != "none"
    cond = SET_TESTS[h["test"]]
    slow_cond = [c.replace("_members", "ys") for c in cond]
    lines = [
        f"def synth({'xs, ys' if two else 'xs'}):",
        "    if not isinstance(xs, (list, tuple)):",
        "        xs = list(xs)  # one-shot iterators: the fallback rereads them",
    ]
    if two:
        lines += ["    if not isinstance(ys, (list, tuple)):", "        ys = list(ys)"]
    lines.append("    try:")
    if two:
        lines.append("        _members = set(ys)")
    if not h["dedup"]:
        lines += [
            f"        return [x for x in xs if {cond[0]}]" if two else "        return list(xs)",
            "    except TypeError:",
            f"        return [x for x in xs if {slow_cond[0]}]"
            if two
            else "        return list(xs)",
        ]
        return "\n".join(lines) + "\n"

    # dedup: seen-set fast path, `not in out` on the list fallback
    lines += [
        "        _seen = set()",
        "        out = []",
        "        for x in xs:",
        f"            if {' and '.join([*cond, 'x not in _seen'])}:",
        "                _seen.add(x)",
        "                out.append(x)",
        "        return out",
        "    except TypeError:",
        "        out = []",
        "        for x in xs:",
        f"            if {' and '.join([*slow_cond, 'x not in out'])}:",
        "                out.append(x)",
        "        return out",
    ]
    return "\n".join(lines) + "\n"


def set_all_template(h: dict) -> str:
    """Set-then-reduce sketch, set_filter's sibling: build a set of `ys` once,
    reduce the membership test over `xs` with all() or any() (subset_check).
    A separate sketch, not a set_filter hole: dedup means nothing under a
    reduction and would double the space with duplicate candidates. Unhashable
    items raise TypeError: the fallback redoes it with list membership."""
    return (
        "\n".join(
            [
                "def synth(xs, ys):",
                "    if not isinstance(xs, (list, tuple)):",
                "        xs = list(xs)  # one-shot iterators: the fallback rereads them",
                "    if not isinstance(ys, (list, tuple)):",
                "        ys = list(ys)",
                "    try:",
                "        _members = set(ys)",
                f"        return {h['reduce']}(x {h['test']} _members for x in xs)",
                "    except TypeError:",
                f"        return {h['reduce']}(x {h['test']} ys for x in xs)",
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
    Sketch(
        "running",
        {
            "init": ["0", "float('-inf')", "float('inf')"],
            "combine": ["acc + x", "max(acc, x)", "min(acc, x)", "max(x, acc + x)"],
            "reverse": [False, True],
        },
        running_template,
    ),
    Sketch(
        "best",
        {
            "init": ["0", "float('-inf')", "float('inf')"],
            "start": ["0", "float('-inf')", "float('inf')"],
            "combine": ["acc + x", "max(x, acc + x)", "min(acc, x)"],
            "keep": ["max(best, acc)", "min(best, acc)", "max(best, x - acc)"],
        },
        best_template,
    ),
    Sketch(
        "index",
        {
            "probe": [
                "none",
                "first_value",
                "first_index",
                "positions",
                "pairs_at_k",
                "complement",
            ],
            "record": ["add", "index", "count"],
            "target": [False, True],
        },
        index_template,
    ),
    Sketch(
        "two_pointer",
        {
            "init": ["0", "float('-inf')"],
            "keep": [
                "max(best, min(a[i], a[j]) * (j - i))",
                "max(best, max(a[i], a[j]) * (j - i))",
                "max(best, (a[i] + a[j]) * (j - i))",
                "max(best, min(a[i], a[j]) * (j - i + 1))",
                "min(best, min(a[i], a[j]) * (j - i))",
            ],
            "cmp": ["<", "<=", ">", ">="],
            "advance": ["i += 1", "j -= 1"],
            "retreat": ["i += 1", "j -= 1"],
        },
        two_pointer_template,
    ),
    Sketch(
        "bitset",
        {
            "shift": ["x", "x + 1"],
            "mask": ["(1 << (t + 1)) - 1", "-1"],
            "extract": [">> t", ">> (t + 1)"],
        },
        bitset_template,
    ),
    Sketch(
        "merge_scan",
        {
            "cmp": ["<", "<=", ">", ">="],
            "take_a": ["a[i]"],
            "take_b": ["b[j]"],
            "drain_a": ["a[i:]", "[]"],
            "drain_b": ["b[j:]", "[]"],
        },
        merge_scan_template,
    ),
    Sketch(
        "hoist",
        {
            "guard": [False, True],
            "aggregate": ["sum(a)", "sum(a) / len(a)", "min(a)", "max(a)"],
            "combine": ["x - agg", "x / agg", "agg - x", "x * agg"],
        },
        hoist_template,
    ),
    Sketch(
        "set_filter",
        {"test": ["none", "in", "not in"], "dedup": [False, True]},
        set_filter_template,
    ),
    Sketch(
        "best_minmax",
        {
            "init": ["1", "0"],
            "start": ["float('-inf')", "0"],
            "ends": [
                "hi * x, lo * x, 1 * x",
                "hi * x, lo * x",
                "hi * x, 1 * x",
                "hi + x, lo + x, x",
            ],
            "keep": ["max(best, hi)", "min(best, lo)"],
        },
        best_minmax_template,
    ),
    Sketch(
        "prefix_dict",
        {
            "seed": ["{0: 1}", "{}"],
            "step": ["total + x", "total ^ x"],
            "probe": ["total - k", "total ^ k", "k - total", "total + k"],
        },
        prefix_dict_template,
    ),
    Sketch(
        "frontier_rtl",
        {
            "pop": ["<", "<=", ">", ">="],
            "emit": ["a[stack[-1]]", "stack[-1] - i", "stack[-1]"],
            "default": ["-1", "0", "None"],
        },
        frontier_rtl_template,
    ),
    Sketch(
        "divisor_sieve",
        {
            "add": ["1", "d", "d * d"],
            "self": ["d", "2 * d"],
            # n // 2 first: where it is right (proper divisors) it skips the
            # empty multiple ranges of every d > n / 2
            "bound": ["n // 2 + 1", "n + 1"],
        },
        divisor_sieve_template,
    ),
    Sketch(
        "count_map",
        {
            "drop": ["0", "1", "None"],
            "lead": ["k - 1", "k"],
            "emit": ["len(counts)", "k - len(counts)", "len(counts) == k"],
        },
        count_map_template,
    ),
    Sketch("set_all", {"test": ["in", "not in"], "reduce": ["all", "any"]}, set_all_template),
    Sketch(
        "eliminate",
        {"pivot": ["search", "first"], "out": ["sign * det", "det", "solve"]},
        eliminate_template,
    ),
    Sketch(
        "thomas",
        {"order": ["dense", "textbook"], "pivot": ["p[i]", "b[i]"]},
        thomas_template,
    ),
    Sketch(
        "band_sweep",
        {"rows": ["p", "q"], "cols": ["q", "p"]},
        band_sweep_template,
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
    # quadfix false positive: reports O(n^3) for sketches x holes x counterexamples, but they run
    # over the fixed SKETCHES registry and the spec's fixed case set, not over the analysed
    # program's size.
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
