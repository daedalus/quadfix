"""SAIR: semantic specifications, written from the mathematical definitions."""

from __future__ import annotations

import functools
import itertools
import operator
import random
from dataclasses import dataclass

from .common import copy_args, lists, run_safe

# ============================================================================
# 1. SAIR - semantic specifications
# ============================================================================


@dataclass
class Counterexample:
    args: tuple
    expected: object
    actual: object

    def __str__(self) -> str:
        shown = ", ".join(repr(a) for a in self.args)
        return f"f({shown}) expected {self.expected!r}, got {self.actual[1]!r}" + (
            "" if self.actual[0] == "ok" else " (raised)"
        )


@dataclass(frozen=True)
class ProofDomain:
    """Input space for --prove: integer lists, optionally a window k."""

    with_k: bool = False  # second argument k, enumerated concretely 1..n+1
    nonneg: bool = False  # values constrained to be >= 0


class Spec:
    """A problem defined by an oracle plus the input sets used to check it."""

    def __init__(
        self,
        name,
        arity_,
        description,
        oracle,
        exhaustive,
        random_cases,
        worst,
        proof_domain=ProofDomain(),
    ):
        self.name = name
        self.arity = arity_
        self.description = description
        self.oracle = oracle
        self._exhaustive = exhaustive  # () -> iterable of arg tuples
        self._random = random_cases  # rng -> iterable of arg tuples
        self.worst = worst  # (n, rng) -> iterable of arg tuples
        self.proof_domain = proof_domain  # input space for --prove
        self._cases = None

    def cases(self):
        """Exhaustive and random cases with their expected outputs, computed once."""
        if self._cases is None:
            rng = random.Random(1234)
            ex = [(a, self.oracle(*copy_args(a))) for a in self._exhaustive()]
            rd = [(a, self.oracle(*copy_args(a))) for a in self._random(rng)]
            self._cases = (ex, rd)
        return self._cases

    def verify(self, fn) -> tuple[Counterexample | None, int]:
        """First counterexample in (exhaustive, then random) order, or None."""
        ex, rd = self.cases()
        for args, expected in itertools.chain(ex, rd):
            got = run_safe(fn, args)
            if got != ("ok", expected):
                return Counterexample(args, expected, got), 0
        return None, len(ex) + len(rd)

    def agrees(self, fn, cex: Counterexample) -> bool:
        return run_safe(fn, cex.args) == ("ok", cex.expected)


NAN = float("nan")  # one shared object: identity matters for set()
UNHASHABLE = [0]


def oracle_nearest(a):
    # r_i = max{ j < i : a_j < a_i }, or -1 if no such j
    return [max((j for j in range(i) if a[j] < a[i]), default=-1) for i in range(len(a))]


def oracle_window(a, k):
    # maximum of every length-k window a[i..i+k-1]; empty when k > len(a)
    return [max(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_histogram(h):
    # max over intervals [i, j] of min(h[i..j]) * (j - i + 1); 0 for empty input
    return max(
        (min(h[i : j + 1]) * (j - i + 1) for i in range(len(h)) for j in range(i, len(h))),
        default=0,
    )


def oracle_duplicate(a):
    # exists i < j with a[i] == a[j]  (Python ==, so NaN != NaN, 1 == True)
    return any(a[i] == a[j] for i in range(len(a)) for j in range(i + 1, len(a)))


def oracle_two_sum(a, t):
    # lexicographically first (i, j), i < j, with a[i] + a[j] == t; None if none
    pairs = ((i, j) for i in range(len(a)) for j in range(i + 1, len(a)))
    return next(((i, j) for i, j in pairs if a[i] + a[j] == t), None)


def oracle_unique(a):
    # a[i] for every i with no j < i where a[j] is a[i] or a[j] == a[i] (list `in`)
    return [a[i] for i in range(len(a)) if not any(a[j] is a[i] or a[j] == a[i] for j in range(i))]


def oracle_drain(a):
    # ((0 + a[0]) + a[1]) + ...: front to back, so float rounding order is fixed
    return functools.reduce(operator.add, a, 0)


def oracle_window_sum(a, k):
    # sum() of every length-k window a[i..i+k-1]; empty when k > len(a)
    return [sum(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_interleave(a):
    # Positions p, r are linked when a[p] == a[r]; p and q are linked when their
    # labels interleave: p < q < r < s with a[p] == a[r] and a[q] == a[s]
    # (e.g. [0, 1, 0, 1]). Each position maps to the smallest position of its
    # component. Bader, Moret, Yan (2001): overlap-graph components.
    n = len(a)
    comp = list(range(n))

    def join(x, y):
        lo, hi = sorted((comp[x], comp[y]))
        for z in range(n):
            if comp[z] == hi:
                comp[z] = lo

    for p, r in itertools.combinations(range(n), 2):
        if a[p] == a[r]:
            join(p, r)
    for p, q, r, s in itertools.combinations(range(n), 4):
        if a[p] == a[r] and a[q] == a[s]:
            join(p, q)
    return comp


def oracle_sliding_window_min(a, k):
    # minimum of every length-k window a[i..i+k-1]; empty when k > len(a)
    return [min(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_merge_two_sorted_lists(a, b):
    # merge two sorted lists into one sorted list
    result = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i] <= b[j]:
            result.append(a[i])
            i += 1
        else:
            result.append(b[j])
            j += 1
    result.extend(a[i:])
    result.extend(b[j:])
    return result


def oracle_prefix_max(a):
    # prefix maximums of a
    if not a:
        return []
    running = a[0]
    result = [running]
    for x in a[1:]:
        running = running if running > x else x
        result.append(running)
    return result


def oracle_majority_vote(a):
    # return the majority element (> n/2 occurrences), or None
    Boyer = 0
    Count = 0
    for x in a:
        if Count == 0:
            Boyer = x
            Count = 1
        elif x == Boyer:
            Count += 1
        else:
            Count -= 1
    # second pass to confirm > n/2
    return Boyer if sum(1 for x in a if x == Boyer) > len(a) // 2 else None


def oracle_cycle_detection(a):
    # start of the cycle in the functional graph i -> a[i]; -1 if it ends
    # (including the empty input, where the walk has no node to start from)
    n = len(a)
    if n == 0:
        return -1
    seen = set()
    x = 0
    while 0 <= x < n:
        if x in seen:
            return x
        seen.add(x)
        x = a[x]
    return -1


def oracle_counting_sort(a):
    # return a sorted copy (works when values are within a known bounded range)
    if not a:
        return []
    lo = min(a)
    hi = max(a)
    count = [0] * (hi - lo + 1)
    for x in a:
        count[x - lo] += 1
    result = []
    for c in range(len(count)):
        result.extend([lo + c] * count[c])
    return result


def oracle_next_greater_element(a):
    # for each index i, smallest j > i with a[j] > a[i]; -1 if none
    n = len(a)
    result = [-1] * n
    stack = []
    for i in range(n - 1, -1, -1):
        while stack and a[stack[-1]] <= a[i]:
            stack.pop()
        if stack:
            result[i] = a[stack[-1]]
        stack.append(i)
    return result


def oracle_levenshtein_dp(a: bytes, b: bytes) -> int:
    """Classic DP O(n·m) – exact Levenshtein distance."""
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(
                prev[i] + 1,  # deletion
                curr[i - 1] + 1,  # insertion
                prev[i - 1] + cost,
            )  # substitution
        prev, curr = curr, prev
    return prev[n]


def oracle_levenshtein_myers(a: bytes, b: bytes) -> int:
    """Myers bit‑parallel exact Levenshtein distance (no D‑budget bail‑out)."""
    if a == b:
        return 0
    if len(a) == 0:
        return len(b)
    if len(b) == 0:
        return len(a)
    if len(a) > len(b):
        a, b = b, a
    n = len(a)
    peq = [0] * 256
    for i, c in enumerate(a):
        peq[c] |= 1 << i
    mask = (1 << n) - 1
    high = 1 << (n - 1)
    pv, mv, score = mask, 0, n
    for c in b:
        eq = peq[c]
        xv = eq | mv
        xh = (((eq & pv) + pv) ^ pv) | eq
        ph = mv | (~(xh | pv) & mask)
        mh = pv & xh
        if ph & high:
            score += 1
        elif mh & high:
            score -= 1
        ph = ((ph << 1) | 1) & mask
        mh = (mh << 1) & mask
        pv = mh | (~(xv | ph) & mask)
        mv = ph & xv
    return score


def oracle_levenshtein_numpy(a: bytes, b: bytes) -> int:
    """numpy‑vectorised DP (the 51× speedup version)."""
    if isinstance(a, list):
        a = bytes(a)
    if isinstance(b, list):
        b = bytes(b)
    if a == b:
        return 0
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    if n > m:
        a, b = b, a
        n, m = m, n
    import numpy as _np

    a_arr = _np.frombuffer(a, dtype=_np.uint8)
    b_arr = _np.frombuffer(b, dtype=_np.uint8)
    idx = _np.arange(m + 1, dtype=_np.int32)
    prev = idx.copy()
    curr = _np.empty(m + 1, dtype=_np.int32)
    diag = _np.empty(m, dtype=_np.int32)
    h = _np.empty(m + 1, dtype=_np.int32)
    for i in range(1, n + 1):
        curr[0] = i
        mism = a_arr[i - 1] != b_arr
        _np.add(prev[:-1], mism, out=diag, casting="unsafe")
        _np.add(prev[1:], 1, out=curr[1:])
        _np.minimum(curr[1:], diag, out=curr[1:])
        _np.subtract(curr, idx, out=h)
        _np.minimum.accumulate(h, out=h)
        _np.add(idx, h, out=curr)
        prev, curr = curr, prev
    return int(prev[m])


def oracle_hamming_distance(a: bytes, b: bytes) -> int:
    """Hamming distance for equal‑length byte sequences (XOR + popcount)."""
    if len(a) != len(b):
        raise ValueError("length mismatch")
    return sum(x != y for x, y in zip(a, b, strict=True))


def oracle_levenshtein_coarse(a: bytes, b: bytes) -> int:
    """Coarse block diff count: number of 64-byte blocks that differ.

    Used as the oracle for the `levenshtein_coarse` spec when the DP table
    would OOM; returns an integer count (not a full script).
    """
    n = max(len(a), len(b))
    block = 64
    diff = 0
    for i in range((n + block - 1) // block):
        start = i * block
        end = min(start + block, len(a))
        block_a = a[start:end]
        block_b = b[start:end] if start < len(b) else b""
        if block_a != block_b:
            diff += 1
    return diff


def oracle_levenshtein_similarity(a: bytes, b: bytes) -> float:
    """Normalised similarity 1 − dist/max_len."""
    if not a and not b:
        return 1.0
    dist = oracle_levenshtein_dp(a, b)
    max_len = max(len(a), len(b))
    return 1.0 - dist / max_len if max_len > 0 else 1.0


def shapes(n: int, rng: random.Random, low: int = 0) -> list[list]:
    """Adversarial shapes: different algorithms hit their worst case on different
    ones, so cost is the maximum over all of them."""
    return [
        list(range(low, low + n)),  # increasing
        list(range(low + n, low, -1)),  # decreasing
        [low + 1] * n,  # constant (ties everywhere)
        [low + (i % 2) for i in range(n)],  # zig-zag
        [rng.randint(low, low + 50) for _ in range(n)],
    ]


SPECS: dict[str, Spec] = {
    "nearest": Spec(
        "nearest",
        1,
        "index of nearest strictly smaller element to the left, or -1",
        oracle_nearest,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "window": Spec(
        "window",
        2,
        "maximum of every window of size k (k >= 1)",
        oracle_window,
        lambda: ((a, k) for a in lists((-1, 0, 1), 0, 6) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
    ),
    "histogram": Spec(
        "histogram",
        1,
        "largest rectangle under a histogram of heights >= 0",
        oracle_histogram,
        lambda: ((h,) for h in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.randint(0, 20) for _ in range(rng.randint(0, 25))],) for _ in range(200)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(nonneg=True),
    ),
    "duplicate": Spec(
        "duplicate",
        1,
        "does any pair i < j satisfy a[i] == a[j]? (any objects)",
        oracle_duplicate,
        # 1 == True, a shared NaN object, a string and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 4)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (list(range(n)),),
            (list(range(n, 0, -1)),),
            (rng.sample(range(10 * n), n),),
        ],
    ),
    "two_sum": Spec(
        "two_sum",
        2,
        "first pair i < j (by i, then j) with a[i] + a[j] == t, or None",
        oracle_two_sum,
        lambda: ((a, t) for a in lists((-1, 0, 1, 2), 0, 5) for t in range(-2, 5)),
        # floats: t - x == y does not imply x + y == t, so exactness is tested
        lambda rng: [
            (
                [
                    rng.choice((-2, -1, 0, 1, 2, True, 0.1, 0.2, 0.3, 1e16))
                    for _ in range(rng.randint(0, 8))
                ],
                rng.choice((-1, 0, 1, 2, 3, 0.3, 0.1 + 0.2, 1e16, 1e16 + 2)),
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s, -1) for s in shapes(n, rng)],  # values >= 0: no pair
        ProofDomain(with_k=True),
    ),
    "unique": Spec(
        "unique",
        1,
        "first occurrences in order, under list membership (`is` or ==)",
        oracle_unique,
        # 1 == True, a shared NaN object, a string and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 4)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(list(range(n)),), (rng.sample(range(10 * n), n),)],
    ),
    "drain": Spec(
        "drain",
        1,
        "sum of a queue consumed front to back (float order matters)",
        oracle_drain,
        lambda: ((a,) for a in lists((1, 0.1, 0.2, 0.3), 0, 4)),
        lambda rng: [
            ([rng.choice((-1, 0, 1, 0.1, 0.2, 0.3, 1e16)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "window_sum": Spec(
        "window_sum",
        2,
        "sum() of every window of size k (k >= 1)",
        oracle_window_sum,
        lambda: ((a, k) for a in lists((-1, 1, 0.1, 1e16), 0, 5) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in (
                [
                    rng.choice((-10, -1, 0, 3, True, 0.1, 0.7, 1e16))
                    for _ in range(rng.randint(0, 30))
                ]
                for _ in range(300)
            )
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
    ),
    "interleave": Spec(
        "interleave",
        1,
        "components of interleaving labels (a..b..a..b), as smallest position",
        oracle_interleave,
        lambda: ((a,) for a in lists((0, 1, 2), 0, 7)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, 3, 4, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 10))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "sliding_window_min": Spec(
        "sliding_window_min",
        2,
        "minimum of every window of size k (k >= 1)",
        oracle_sliding_window_min,
        lambda: ((a, k) for a in lists((-1, 0, 1), 0, 6) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
    ),
    "merge_two_sorted_lists": Spec(
        "merge_two_sorted_lists",
        2,
        "merge two sorted lists into one sorted list",
        oracle_merge_two_sorted_lists,
        lambda: (
            (a, b)
            for a in lists((-1, 0, 1), 0, 6)
            for b in lists((-1, 0, 1), 0, 6)
            if a == sorted(a) and b == sorted(b)
        ),
        lambda rng: [
            (
                sorted([rng.randint(-10, 10) for _ in range(rng.randint(0, 10))]),
                sorted([rng.randint(-10, 10) for _ in range(rng.randint(0, 10))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                sorted([rng.randint(-10, 10) for _ in range(n)]),
                sorted([rng.randint(-10, 10) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
    "prefix_max": Spec(
        "prefix_max",
        1,
        "running maximum of a",
        oracle_prefix_max,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "majority_vote": Spec(
        "majority_vote",
        1,
        "element occurring more than n/2 times, or None",
        oracle_majority_vote,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.choice((-2, -1, 0, 1, 2)) for _ in range(rng.randint(0, 12))],)
            for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "cycle_detection": Spec(
        "cycle_detection",
        1,
        "start of cycle in functional graph i -> a[i] (Floyd tortoise/hare)",
        oracle_cycle_detection,
        lambda: (
            (list(a),)
            for n in range(0, 7)
            for a in ([] if n == 0 else itertools.product(range(n), repeat=n))
        ),
        lambda rng: [
            ([rng.randrange(n) for _ in range(n)],) for n in range(1, 12) for _ in range(10)
        ],
        lambda n, rng: [([rng.randrange(n) for _ in range(n)],) for _ in range(5)],
    ),
    "counting_sort": Spec(
        "counting_sort",
        1,
        "sorted copy of bounded-integer list via counting sort",
        oracle_counting_sort,
        # negatives needed to catch the no-offset decoy (IndexError)
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 20))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng, low=-10)],
    ),
    "next_greater_element": Spec(
        "next_greater_element",
        1,
        "next greater element to the right for each index; -1 if none",
        oracle_next_greater_element,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 15))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "levenshtein_dp": Spec(
        "levenshtein_dp",
        2,
        "classic O(n·m) DP Levenshtein distance",
        oracle_levenshtein_dp,
        lambda: ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
    "levenshtein_myers": Spec(
        "levenshtein_myers",
        2,
        "Myers bit-parallel O(ND) Levenshtein distance (no bail-out)",
        oracle_levenshtein_myers,
        lambda: ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
    "levenshtein_numpy": Spec(
        "levenshtein_numpy",
        2,
        "numpy-vectorised DP Levenshtein distance (51× speedup)",
        oracle_levenshtein_numpy,
        lambda: ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
    "levenshtein_coarse": Spec(
        "levenshtein_coarse",
        2,
        "block-level coarse diff script (64-byte blocks)",
        oracle_levenshtein_coarse,
        lambda: (
            (a, b)
            for a in lists(bytes([0, 1]), 0, 4)
            for b in lists(bytes([0, 1]), 0, 4)
            if max(len(a), len(b)) > 4
        ),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(rng.randint(5, 20))]),
                bytes([rng.randint(0, 1) for _ in range(rng.randint(5, 20))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
    "hamming_distance": Spec(
        "hamming_distance",
        2,
        "Hamming distance over equal-length byte sequences",
        oracle_hamming_distance,
        lambda: (
            (a, b)
            for a in lists(bytes([0, 1]), 0, 4)
            for b in lists(bytes([0, 1]), 0, 4)
            if len(a) == len(b)
        ),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for n in range(1, 15)
            for _ in range(30)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
    "levenshtein_similarity": Spec(
        "levenshtein_similarity",
        2,
        "normalised Levenshtein similarity (1 − dist/max_len)",
        oracle_levenshtein_similarity,
        lambda: ((a, b) for a in lists(bytes([0, 1]), 0, 4) for b in lists(bytes([0, 1]), 0, 4)),
        lambda rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
                bytes([rng.randint(0, 1) for _ in range(rng.randint(0, 10))]),
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (
                bytes([rng.randint(0, 1) for _ in range(n)]),
                bytes([rng.randint(0, 1) for _ in range(n)]),
            )
            for _ in range(5)
        ],
    ),
}
