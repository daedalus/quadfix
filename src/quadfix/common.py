"""Small shared utilities and process-wide state."""

from __future__ import annotations

import hashlib
import heapq
import inspect
import itertools
import signal
import traceback
from collections import deque
from collections.abc import Callable, Iterable
from dataclasses import dataclass

FAILURES: list[str] = []


@dataclass(frozen=True)
class StoredCounterexample:
    """A known-bad input with its oracle value, kept for later stages to
    replay before they generate fresh cases (identification mismatches, decoy
    failures, rewrite re-verification diffs)."""

    spec: str
    args: tuple
    expected: object
    source: str  # the stage that found it, e.g. "identify" / "decoy <n>"

    def __str__(self) -> str:
        shown = ", ".join(repr(a) for a in self.args)
        return f"{self.spec}({shown}) = {self.expected!r} [{self.source}]"

    @property
    def repro(self) -> str:
        return f"quadfix.SPECS[{self.spec!r}].oracle(*{self.args!r})"


STORE_LIMIT = 64  # counterexamples kept per spec; the oldest go first (bounded memory)


class CounterexampleStore:
    """Per spec, an insertion-ordered dict keyed by the input's repr: O(1)
    dedupe and lookup, at most STORE_LIMIT entries per spec. Iterates, counts
    and clears like the list it replaces."""

    def __init__(self, limit: int = STORE_LIMIT) -> None:
        self.limit = limit
        self._by_spec: dict[str, dict[str, StoredCounterexample]] = {}

    def add(self, entry: StoredCounterexample) -> bool:
        entries = self._by_spec.setdefault(entry.spec, {})
        key = repr(entry.args)
        if key in entries:
            return False

        entries[key] = entry
        if len(entries) > self.limit:
            del entries[next(iter(entries))]

        return True

    def for_spec(self, spec: str) -> list[StoredCounterexample]:
        return list(self._by_spec.get(spec, {}).values())

    def specs(self) -> list[str]:
        return [name for name, entries in self._by_spec.items() if entries]

    def __iter__(self):
        for entries in self._by_spec.values():
            yield from entries.values()

    def __len__(self) -> int:
        return sum(len(entries) for entries in self._by_spec.values())

    def __contains__(self, entry: object) -> bool:
        return isinstance(entry, StoredCounterexample) and entry in self.for_spec(entry.spec)

    def clear(self) -> None:
        self._by_spec.clear()


COUNTEREXAMPLES = CounterexampleStore()


def record_counterexample(spec: str, args: tuple, expected: object, source: str) -> None:
    """Remember a failing input (a snapshot: later mutation of args is not seen);
    identify() records one per spec it rejects."""
    COUNTEREXAMPLES.add(StoredCounterexample(spec, copy_args(args), expected, source))


def counterexamples_for(spec: str) -> list[tuple]:
    """(args, expected) recorded for this spec, from any stage, oldest first."""
    return [(e.args, e.expected) for e in COUNTEREXAMPLES.for_spec(spec)]


def check(cond: bool, message: str) -> None:
    """Record a self-check. The run continues; the exit status reports failures."""
    if not cond:
        FAILURES.append(message)
        print(f"  !! SELF-CHECK FAILED: {message}")


def section(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def table(headers: list[str], rows: list[list]) -> None:
    # quadfix false positive: reports O(n^2) for rows of rows, but the work is one visit per
    # cell, linear in the number of cells printed.
    rows = [[str(c) for c in r] for r in rows]
    widths = [
        max(len(h), *(len(r[i]) for r in rows)) if rows else len(h) for i, h in enumerate(headers)
    ]
    print("  " + "  ".join(h.ljust(w) for h, w in zip(headers, widths)))
    print("  " + "  ".join("-" * w for w in widths))
    for r in rows:
        print("  " + "  ".join(c.ljust(w) for c, w in zip(r, widths)))


def short_hash(text: str, n: int = 12) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:n]


COPY_DEPTH = 4  # tree-shaped cases nest a few levels; deeper is left shared
# exact types with nothing to copy: most items of a case, kept without a call each
LEAF_TYPES = frozenset({int, bool, float, str, bytes, type(None)})


def copy_args(args: tuple) -> tuple:
    """Implementations may mutate their inputs; give each call a fresh copy of
    every list/tuple/dict up to COPY_DEPTH, or an in-place routine corrupts the
    cached case. Deeper structures (or endless ones) are left shared."""

    def copy(x, depth):
        if depth > COPY_DEPTH:
            return x
        below = depth + 1
        if isinstance(x, list):
            return [y if type(y) in LEAF_TYPES else copy(y, below) for y in x]
        if isinstance(x, tuple):
            return tuple([y if type(y) in LEAF_TYPES else copy(y, below) for y in x])
        if isinstance(x, dict):
            return {k: copy(v, below) for k, v in x.items()}
        return x

    return tuple([x if type(x) in LEAF_TYPES else copy(x, 0) for x in args])


class HarnessAbort(BaseException):
    """quadfix stopping a call itself (budget, proof deadline): never a behaviour."""


# What a call into user code may raise as its behaviour: anything, since a target's
# `sys.exit(0)` or `asyncio.CancelledError` is a BaseException. Every handler
# passes what it caught to reraise_abort first.
CALL_ERRORS = (BaseException,)


def reraise_abort(exc: BaseException) -> None:
    """Re-raise what is not the call's own: quadfix's aborts, Ctrl-C (it belongs to
    the user) and the exception of a caller's alarm (e.g. pytest-timeout)."""
    if isinstance(exc, (Exception, SystemExit)):
        return
    if isinstance(exc, (HarnessAbort, KeyboardInterrupt)) or _from_alarm(exc):
        raise exc


def _from_alarm(exc: BaseException) -> bool:
    """True when the SIGALRM handler in place raised exc: its code is in the traceback."""
    if not hasattr(signal, "SIGALRM"):
        return False
    handler = getattr(signal.getsignal(signal.SIGALRM), "__code__", None)
    frames = traceback.walk_tb(exc.__traceback__)
    return handler is not None and any(frame.f_code is handler for frame, _ in frames)


def run_safe(fn: Callable, args: tuple):
    """Observable behaviour = return value, or the type of the exception raised."""
    try:
        return ("ok", fn(*copy_args(args)))
    except CALL_ERRORS as exc:  # exceptions are behaviour here
        reraise_abort(exc)
        return ("raise", type(exc).__name__)


COMPENSATED_SUM_SINCE = (3, 12)  # sum() of floats is compensated (Neumaier) from here
UNKNOWN = "unknown"  # behaviour kind of a call stopped over budget: no answer, not a result


def is_unknown(behaviour) -> bool:
    """True for a call that was aborted over budget. Whether a program halts is
    undecidable, so an abort says nothing about what the call would have done."""
    return isinstance(behaviour, tuple) and bool(behaviour) and behaviour[0] == UNKNOWN


def same_behaviour(got, want) -> bool:
    """`got == want`, where an ambiguous truth value (numpy array) means 'differs'
    and an aborted call (`unknown`) equals nothing, itself included."""
    if is_unknown(got) or is_unknown(want):
        return False
    try:
        return bool(got == want)
    except (ValueError, TypeError):
        # e.g. ("ok", array) == ("ok", [1]) -> elementwise array, no single answer
        return False


def arity(fn: Callable) -> int:
    return len(inspect.signature(fn).parameters)


def load(src: str, tag: str) -> Callable:
    """Compile a source string holding exactly one function and return it."""
    filename = f"<acl:{tag}>"
    namespace = {"deque": deque, "heapq": heapq}
    exec(compile(src, filename, "exec"), namespace)  # noqa: S102 - our own sources
    fns = [
        v
        for v in namespace.values()
        if inspect.isfunction(v) and v.__code__.co_filename == filename
    ]
    if len(fns) != 1:
        raise ValueError(f"{tag}: expected exactly one function, found {len(fns)}")
    return fns[0]


def lists(alphabet: Iterable, lo: int, hi: int) -> Iterable[list]:
    # quadfix false positive: reports O(alphabet*hi), but the product is the
    # bounded-exhaustive enumeration itself: a spec's case list, exponential by
    # design over tiny alphabets and lengths.
    for n in range(lo, hi + 1):
        for t in itertools.product(alphabet, repeat=n):
            yield list(t)


# ---- static bounds ----------------------------------------------------------

EXPONENTIAL_DEGREE = 10**6  # above every power of n a bound can hold


def factor_degree(factor: str) -> int:
    """`n` -> 1, `n^2` -> 2, `2^n` -> EXPONENTIAL_DEGREE."""
    _base, _caret, exponent = factor.partition("^")
    if not exponent:
        return 1
    return int(exponent) if exponent.isdigit() else EXPONENTIAL_DEGREE
