"""Spec-independent behavioural signatures used for convergence."""

from __future__ import annotations

import hashlib
from collections.abc import Callable

from .common import arity, lists, run_safe


def _g_plain(k):
    # k -> k + (k % 3): rows of width 0, 1 and 2, an empty row at 0
    return k + (k % 3)


def _g_wild(k):
    # k -> (3 * k + 1) % 5: non-monotone, rows above and below the diagonal
    return (3 * k + 1) % 5


def _k_ramp(k):
    return k


def _k_square(k):
    return k * k + 1


def _f_span(k, j):
    return j - k


def _f_weight(k, j):
    return (k + 1) * (j + 2)


# quadfix false positive: reports O(n^4) for the nested comprehensions below, but every range and
# tuple is a fixed constant, so building the tables costs O(1) in any input size.
PROBES = {
    1: [(a,) for a in lists((0, 1, 2), 0, 6)],
    2: [(a, k) for a in lists((0, 1, 2), 0, 5) for k in range(1, len(a) + 2)],
    # (n, g, f): the row bounds and the term value arrive as callables
    3: [(n, g, f) for n in range(6) for g in (_g_plain, _g_wild) for f in (_f_span, _f_weight)],
    # (n, M, f, g): a window of half-width M around the shift, negative included
    4: [
        (n, M, f, g)
        for n in range(-2, 3)
        for M in range(-1, 4)
        for f in (_k_ramp, _k_square)
        for g in (_k_square, _k_ramp)
    ],
}


def behaviour_signature(fn: Callable) -> str:
    # no probe for arity 0 or > 4: the signature is then just the empty probe run
    h = hashlib.sha256()
    for args in PROBES.get(arity(fn), []):
        h.update(repr(run_safe(fn, args)).encode())
    return h.hexdigest()[:12]
