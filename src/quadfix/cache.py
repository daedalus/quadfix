"""Disk cache of the expensive stages' results, keyed by function hashes (--cache).

A run with --cache keeps what it computed in .cache/quadfix/cache.pkl under the
current directory (static AIR per function, identification results, the chosen
replacement per spec, completed proofs) and a later run on unchanged code finds
them by key and skips the work.

A key is a digest of the function itself: its code, defaults, closure cells and
the values of the globals it reads (function_hash). Values the digest cannot see
into are marked by identity, so they differ per process: a miss, never a wrong
hit.

The file is a pickle: loading it runs whatever it encodes, so --cache trusts
the cache file exactly like --run trusts the program it analyzes. Both are
opt-in.
"""

from __future__ import annotations

import hashlib
import marshal
import os
import pickle
import reprlib
import sys
import tempfile
import types
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import fields, is_dataclass
from functools import wraps
from typing import TypeVar, cast

CACHE_DIR = os.path.join(".cache", "quadfix")
CACHE_FILE = "cache.pkl"
# Bump when a cached value's meaning changes (a stage's algorithm, a report
# shape): every entry from an older version is discarded on load.
CACHE_VERSION = 4
MAX_ENTRIES = 4096  # least recently used go first: the file stays bounded
MAX_DEPTH = 4  # nested values hashed before falling back to an identity marker
MAX_ITEMS = 256  # container items hashed before falling back
MAX_REPR = 4096  # characters of one value's repr kept verbatim

_SIMPLE = (type(None), bool, int, float, complex, str, bytes)
_STABLE_CALLABLES = (
    types.BuiltinFunctionType,  # len, list.append
    types.MethodDescriptorType,  # str.join
    types.WrapperDescriptorType,  # object.__init__
)
_REPR = reprlib.Repr()


def _text_digest(value: str | bytes) -> str:
    """repr for short text, length plus digest for long: truncating would let
    two strings that share a prefix collide."""
    data = value.encode() if isinstance(value, str) else value
    if len(data) <= MAX_REPR:
        return repr(value)
    return f"{type(value).__name__}[{len(data)}]:{hashlib.sha256(data).hexdigest()}"


def _simple_digest(value) -> str:
    if isinstance(value, (str, bytes)):
        return _text_digest(value)
    text = repr(value)
    if len(text) <= MAX_REPR:
        return text
    return f"{type(value).__name__}:{hashlib.sha256(text.encode()).hexdigest()}"


def _unknown_digest(value) -> str:
    """Opaque state, marked by identity: the same object in this process hits,
    another object (or another process) misses. repr helps tell a recycled id
    apart."""
    kind = f"{type(value).__module__}.{type(value).__qualname__}"
    return f"<{kind}@{id(value):x}:{_REPR.repr(value)}>"


def _referenced_names(code) -> set[str]:
    """Every name the code, and the code nested in it, can look up."""
    names = set(code.co_names)
    for const in code.co_consts:
        if isinstance(const, types.CodeType):
            names |= _referenced_names(const)
    return names


def _code_digest(code) -> str:
    return hashlib.sha256(marshal.dumps(code)).hexdigest()


def _function_digest(fn: Callable, depth: int, on_path: frozenset[int]) -> str:
    code = getattr(fn, "__code__", None)
    if code is None:
        return "callable:" + _callable_digest(fn)
    path = on_path | {id(fn)}
    parts = ["code:" + _code_digest(code)]
    owner = getattr(fn, "__self__", None)
    if owner is not None:
        parts.append("self:" + _value_digest(owner, depth + 1, path))
    for field in ("__defaults__", "__kwdefaults__"):
        parts.append(f"{field}:" + _value_digest(getattr(fn, field, None), depth + 1, path))
    for cell in getattr(fn, "__closure__", None) or ():
        try:
            contents = cell.cell_contents
        except ValueError:  # an empty cell
            parts.append("cell:empty")
            continue
        parts.append("cell:" + _value_digest(contents, depth + 1, path))
    scope = getattr(fn, "__globals__", {})
    for name in sorted(_referenced_names(code)):
        if name in scope:
            parts.append(f"global {name}:" + _value_digest(scope[name], depth + 1, path))
    return hashlib.sha256("\x1f".join(parts).encode()).hexdigest()


def _callable_digest(fn: Callable) -> str:
    module = getattr(fn, "__module__", type(fn).__module__)
    qualname = getattr(fn, "__qualname__", type(fn).__qualname__)
    name = f"{module}.{qualname}"
    if isinstance(fn, _STABLE_CALLABLES):
        return name  # a builtin's behaviour is fixed by its name
    return f"{name}:{_unknown_digest(fn)}"  # a callable object carries state


def _record_digest(value, depth: int, path: frozenset[int]) -> str:
    """A dataclass instance as its field name -> digest pairs (ProofDomain)."""
    contents = ",".join(
        f"{field.name}={_value_digest(getattr(value, field.name), depth + 1, path)}"
        for field in fields(value)
    )
    return f"{type(value).__qualname__}({contents})"


def _mapping_digest(value: dict, depth: int, path: frozenset[int]) -> str:
    if len(value) > MAX_ITEMS:
        return _unknown_digest(value)
    pairs = sorted(
        f"{_value_digest(k, depth + 1, path)}={_value_digest(v, depth + 1, path)}"
        for k, v in value.items()
    )
    return "dict{" + ",".join(pairs) + "}"


def _sequence_digest(value, depth: int, path: frozenset[int]) -> str:
    if len(value) > MAX_ITEMS:
        return _unknown_digest(value)
    items = [_value_digest(v, depth + 1, path) for v in value]
    if isinstance(value, (set, frozenset)):
        items.sort()  # iteration order of a set is not content
    return f"{type(value).__name__}(" + ",".join(items) + ")"


def _nested_digest(value, depth: int, path: frozenset[int]) -> str | None:
    """Digest of a record, dict or list-like container; None for anything else."""
    if is_dataclass(value) and not isinstance(value, type):
        return _record_digest(value, depth, path)
    if isinstance(value, dict):
        return _mapping_digest(value, depth, path)
    if isinstance(value, (list, tuple, set, frozenset)):
        return _sequence_digest(value, depth, path)
    return None


def _value_digest(value, depth: int = 0, on_path: frozenset[int] = frozenset()) -> str:
    if isinstance(value, _SIMPLE):
        return _simple_digest(value)
    if isinstance(value, types.ModuleType):
        return "module:" + value.__name__
    if isinstance(value, type):
        return f"type:{value.__module__}.{value.__qualname__}"
    if id(value) in on_path:
        return f"{type(value).__qualname__}<cycle>"
    if depth > MAX_DEPTH:
        return _unknown_digest(value)
    path = on_path | {id(value)}
    nested = _nested_digest(value, depth, path)
    if nested is not None:
        return nested
    if callable(value):
        return "fn:" + _function_digest(value, depth + 1, path)
    return _unknown_digest(value)


def function_hash(fn: Callable) -> str:
    """A digest of what fn computes: its code, defaults, closure cells and the
    values of the globals it reads. Equal digests mean the cache treats them as
    the same function; anything it cannot see into makes them differ (a miss),
    it never makes two different functions share one."""
    return _function_digest(fn, 0, frozenset())


def cache_key(kind: str, *parts) -> str:
    """The entry name for one result: its stage and the inputs that decide it."""
    joined = "\x1f".join(repr(part) for part in parts)
    return f"{kind}:{hashlib.sha256(joined.encode()).hexdigest()}"


def _load_entries(path: str) -> dict[str, object]:
    try:
        with open(path, "rb") as fh:
            payload = pickle.load(fh)  # noqa: S301 - --cache is opt-in, like --run
    except FileNotFoundError:
        return {}
    except Exception as exc:  # noqa: BLE001 - a cache is never worth crashing the run
        print(f"quadfix: ignoring unreadable cache {path}: {exc}", file=sys.stderr)
        return {}
    if not isinstance(payload, dict) or payload.get("version") != CACHE_VERSION:
        return {}  # an older layout: its entries mean something else now
    entries = payload.get("entries")
    return entries if isinstance(entries, dict) else {}


def _picklable(value) -> bool:
    try:
        pickle.dumps(value)
    except Exception:  # noqa: BLE001 - e.g. a proof of a function returning a lock
        return False
    return True


class ResultCache:
    """Results by key, persisted as one pickle file, bounded by MAX_ENTRIES.

    get() returns None for a miss: None is not a cacheable result."""

    def __init__(self, path: str):
        self.path = path
        self.entries: dict[str, object] = _load_entries(path)
        self.dirty = False

    def get(self, key: str):
        if key not in self.entries:
            return None
        value = self.entries.pop(key)
        self.entries[key] = value  # most recently used last: the cap drops the oldest
        return value

    def put(self, key: str, value: object) -> None:
        self.entries.pop(key, None)
        self.entries[key] = value
        self.dirty = True
        while len(self.entries) > MAX_ENTRIES:
            del self.entries[next(iter(self.entries))]

    def _payload(self) -> bytes:
        payload = {"version": CACHE_VERSION, "entries": self.entries}
        try:
            return pickle.dumps(payload, protocol=pickle.HIGHEST_PROTOCOL)
        except Exception:  # noqa: BLE001 - drop the entries that cannot be stored
            self.entries = {k: v for k, v in self.entries.items() if _picklable(v)}
            payload = {"version": CACHE_VERSION, "entries": self.entries}
            return pickle.dumps(payload, protocol=pickle.HIGHEST_PROTOCOL)

    def save(self) -> None:
        """Write the file atomically (a reader never sees a half write)."""
        if not self.dirty:
            return
        directory = os.path.dirname(self.path) or "."
        try:
            os.makedirs(directory, exist_ok=True)
            data = self._payload()
            fd, tmp = tempfile.mkstemp(dir=directory, prefix=".cache-", suffix=".tmp")
            try:
                with os.fdopen(fd, "wb") as fh:
                    fh.write(data)
                os.replace(tmp, self.path)
            except OSError:
                os.unlink(tmp)
                raise
        except OSError as exc:
            print(f"quadfix: cannot write cache {self.path}: {exc}", file=sys.stderr)
            return
        self.dirty = False


_CACHE: ResultCache | None = None


def enable_cache(path: str | None = None) -> ResultCache:
    """Load the cache at path (default: .cache/quadfix/cache.pkl under the
    current directory) and make it the one the stages consult."""
    global _CACHE
    if path is None:
        path = os.path.join(os.getcwd(), CACHE_DIR, CACHE_FILE)
    _CACHE = ResultCache(path)
    return _CACHE


def active_cache() -> ResultCache | None:
    return _CACHE


def flush_cache() -> None:
    if _CACHE is not None:
        _CACHE.save()


def disable_cache() -> None:
    global _CACHE
    _CACHE = None


@contextmanager
def cache_session(enabled: bool) -> Iterator[None]:
    """A --cache run: entries are saved at the end, errors and Ctrl+C included."""
    if enabled:
        enable_cache()
    try:
        yield
    finally:
        flush_cache()


def cached(kind: str, compute: Callable[[], object], *parts, keep=None):
    """compute()'s result, from the cache when --cache is on and the key is
    there; `keep` decides whether a fresh result is stored."""
    cache = _CACHE
    if cache is None:
        return compute()
    key = cache_key(kind, *parts)
    hit = cache.get(key)
    if hit is not None:
        return hit
    value = compute()
    if keep is None or keep(value):
        cache.put(key, value)
    return value


F = TypeVar("F", bound=Callable)


def cache_result(
    kind: str | None = None, keep: Callable[[object], bool] | None = None
) -> Callable[[F], F]:
    """Decorator: keep the decorated function's results in the --cache store.

        @cache_result()
        def slow(xs, k=1): ...

    The key is the function's own code and defaults plus a digest of each
    call's arguments, where a function argument contributes its function_hash
    (so identify(f) is keyed by f's hash). Editing the decorated function is a
    new key. `keep` decides whether a result is stored; None is never stored (it
    is the store's miss marker). With --cache off the call is untouched."""

    def decorate(fn: F) -> F:
        label = kind if kind is not None else str(getattr(fn, "__qualname__", repr(fn)))
        code_obj = getattr(fn, "__code__", None)
        code = _code_digest(code_obj) if code_obj is not None else repr(fn)
        defaults = repr((getattr(fn, "__defaults__", None), getattr(fn, "__kwdefaults__", None)))

        @wraps(fn)
        def wrapper(*args, **kwargs):
            if _CACHE is None:
                return fn(*args, **kwargs)

            return cached(
                label,
                lambda: fn(*args, **kwargs),
                code,
                defaults,
                _value_digest(args),
                _value_digest(tuple(sorted(kwargs.items()))),
                keep=keep,
            )

        return cast(F, wrapper)

    return decorate
