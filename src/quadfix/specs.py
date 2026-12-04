"""SAIR: semantic specifications, written from the mathematical definitions."""

from __future__ import annotations

import itertools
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
}
