"""Spec-independent behavioural signatures used for convergence."""

from __future__ import annotations

import hashlib
from collections.abc import Callable

from .common import arity, lists, run_safe

PROBES = {
    1: [(a,) for a in lists((0, 1, 2), 0, 6)],
    2: [(a, k) for a in lists((0, 1, 2), 0, 5) for k in range(1, len(a) + 2)],
}


def behaviour_signature(fn: Callable) -> str:
    h = hashlib.sha256()
    for args in PROBES[arity(fn)]:
        h.update(repr(run_safe(fn, args)).encode())
    return h.hexdigest()[:12]
