"""Loading and parsing target programs under a line budget."""

from __future__ import annotations

import inspect
import itertools
import os
import shutil
import signal
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Any

from .air import COMPREHENSIONS, DEF_TYPES, line_of, own_walk, ts_text, ts_walk
from .common import CALL_ERRORS, UNKNOWN, HarnessAbort, copy_args, is_unknown, reraise_abort

TRACKED_FILES: set[str] = set()

SUPPRESS_TAG = "quadfix false positive:"  # `# quadfix false positive: REASON` inside a function


CALL_SECONDS = 20.0  # wall-clock backstop for one call (POSIX, main thread)


class BudgetExceeded(HarnessAbort):
    """BaseException so that a target's own `except Exception` cannot swallow
    the abort (the tracer switches itself off after its first raise)."""


@contextmanager
def wall_clock(seconds: float | None = None) -> Iterator[None]:
    """Abort the block with BudgetExceeded after `seconds` of wall clock. The line
    tracer only counts tracked code, so this is what stops a runaway in a helper
    module. Needs SIGALRM and the main thread, otherwise it does nothing; a
    caller's own alarm is kept, and wins when it is due first. A single call into
    C (one huge `pow`, `sum(range(10**12))`) is not interrupted until it returns:
    Python handles signals between bytecodes."""
    seconds = CALL_SECONDS if seconds is None else seconds
    on_main = threading.current_thread() is threading.main_thread()
    if not seconds or not hasattr(signal, "setitimer") or not on_main:
        yield
        return
    outer_delay, outer_interval = signal.getitimer(signal.ITIMER_REAL)
    if outer_delay and outer_delay <= seconds:
        yield  # the caller's alarm fires first, with its own handler
        return

    def on_alarm(_signum, _frame):
        raise BudgetExceeded(f"more than {seconds:g} s")

    start = time.perf_counter()
    old_handler = signal.signal(signal.SIGALRM, on_alarm)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        try:
            signal.setitimer(signal.ITIMER_REAL, 0)
        finally:
            signal.signal(signal.SIGALRM, signal.SIG_DFL if old_handler is None else old_handler)
            if outer_delay:
                left = max(0.001, outer_delay - (time.perf_counter() - start))
                signal.setitimer(signal.ITIMER_REAL, left, outer_interval)


CALL_MEMORY = 256 * 1024 * 1024  # address-space headroom for one call into user code


def _address_space() -> int | None:
    """Bytes of address space the process has mapped (Linux), None where unknown."""
    try:
        with open("/proc/self/statm", encoding="ascii") as fh:
            pages = int(fh.read().split()[0])
        return pages * os.sysconf("SC_PAGE_SIZE")
    except (OSError, ValueError, IndexError):
        return None


@contextmanager
def memory_cap(limit: int | None = None) -> Iterator[None]:
    """Abort allocations past `limit` bytes of headroom with MemoryError. The line
    tracer counts Python lines and the wall clock fires between bytecodes, so one
    C call that allocates (`open(fd, "rb").read()` on an endless fd) ran until the
    OOM killer took the process. Steps aside where RLIMIT_AS or /proc is missing;
    a backstop, not a sandbox: user code can still raise its own soft limit."""
    limit = CALL_MEMORY if limit is None else limit
    try:
        import resource
    except ImportError:  # Windows: no rlimits
        yield
        return
    if not hasattr(resource, "RLIMIT_AS"):
        yield
        return
    current = _address_space()
    if current is None:
        yield
        return
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = current + limit
    for bound in (soft, hard):  # never raise the caller's own limit
        if bound != resource.RLIM_INFINITY:
            cap = min(cap, bound)
    if cap <= current:  # the caller's limit is already tighter than the headroom
        yield
        return
    resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
    try:
        yield
    finally:
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))


STDIO_FDS = (0, 1, 2)
_STDIO_COPIES: dict[int, tuple[int, int, int]] = {}  # fd -> (private dup, st_dev, st_ino)


PRIVATE_FD_HEADROOM = 16  # copies sit this far below the fd limit
PRIVATE_FD_CEILING = 1 << 20  # Linux's default hard limit; RLIM_INFINITY is not an fd


def _private_dup(fd: int) -> int:
    """A copy of fd near the top of the fd range, far above the small ints a
    generated input hands to `open()` or `os.close()` (fds 3, 4, 5 were hit).
    Falls back to the lowest free fd where fcntl is missing (Windows)."""
    try:
        import fcntl
        import resource
    except ImportError:
        return os.dup(fd)

    soft = resource.getrlimit(resource.RLIMIT_NOFILE)[0]
    if soft == resource.RLIM_INFINITY:
        soft = PRIVATE_FD_CEILING
    floor = max(soft - PRIVATE_FD_HEADROOM, len(STDIO_FDS))
    return fcntl.fcntl(fd, fcntl.F_DUPFD_CLOEXEC, floor)


def save_stdio() -> tuple:
    """Before a call into user code: the stream objects and the identity of each
    open stdio fd, with a private copy of the fd kept for restore_stdio. The
    copy is renewed only when the harness itself moved the fd (pytest capture).
    Until restore_stdio, sys.stdout is sys.stderr."""
    # quadfix false positive: reports O(n^2) and a hidden slice copy, but the loop runs over the
    # three STDIO_FDS and `copy[1:]` slices a 3-tuple: O(1).
    seen = []
    for fd in STDIO_FDS:
        try:
            st = os.fstat(fd)
        except OSError:
            continue  # closed before the call: nothing to give back

        seen.append((fd, st.st_dev, st.st_ino))
        copy = _STDIO_COPIES.get(fd)
        if copy is not None and copy[1:] == (st.st_dev, st.st_ino):
            continue

        if copy is not None:
            os.close(copy[0])
        _STDIO_COPIES[fd] = (_private_dup(fd), st.st_dev, st.st_ino)

    # stdout carries only the report: the call's prints go to stderr, so a
    # target that prints cannot break `--json`
    streams = (sys.stdin, sys.stdout, sys.stderr)
    sys.stdout = sys.stderr
    return streams, seen


def restore_stdio(saved: tuple) -> None:
    """After the call: put back each stdio fd that no longer names its file, and
    the stream objects. A target handed an int path runs `open(1)`, whose file
    object closes fd 1; the report then died with EBADF and no output."""
    streams, seen = saved
    sys.stdin, sys.stdout, sys.stderr = streams
    for fd, dev, ino in seen:
        if not _names_file(fd, dev, ino):
            os.dup2(_STDIO_COPIES[fd][0], fd)


def _names_file(fd: int, dev: int, ino: int) -> bool:
    """fd is open on the file (dev, ino); False when the call closed or replaced it."""
    try:
        st = os.fstat(fd)
    except OSError:
        return False
    return (st.st_dev, st.st_ino) == (dev, ino)


def _is_open(fd: int) -> bool:
    try:
        os.fstat(fd)
    except OSError:
        return False
    return True


def _flush_stdout() -> None:
    """Push out text buffered for fd 1 while fd 1 still names the file it was meant for."""
    for stream in (sys.stdout, sys.__stdout__):
        if stream is not None and not stream.closed:
            stream.flush()


@contextmanager
def stdout_to_stderr() -> Iterator[None]:
    """Point fd 1 and sys.stdout at stderr for the block, which runs user code: a raw
    `os.write(1, ...)`, `sys.__stdout__`, a child process or a C extension wrote into the
    report. Once around the whole analysis, so a call pays nothing for it. Text still in
    C's own stdio buffer afterwards (an extension's unflushed `printf`) escapes it."""
    stdout_fd, stderr_fd = STDIO_FDS[1:]
    if not (_is_open(stdout_fd) and _is_open(stderr_fd)):
        yield  # `2>&-`: nowhere to redirect to
        return

    _flush_stdout()
    stream, keep = sys.stdout, _private_dup(stdout_fd)
    os.dup2(stderr_fd, stdout_fd)
    sys.stdout = sys.stderr
    try:
        yield
    finally:
        sys.stdout = stream
        try:
            _flush_stdout()
        finally:
            os.dup2(keep, stdout_fd)
            os.close(keep)


@dataclass(frozen=True)
class _Caller:
    """What sandboxed_calls took away: the caller's directory and stdin."""

    home: str
    scratch: str
    stdin: int | None  # private copies of the caller's fd 0 and of /dev/null;
    empty: int | None  # None when fd 0 is closed


_CALLERS: list[_Caller] = []  # one per active sandboxed_calls
# signals whose default is to die on the spot, without the `finally` blocks
KILLING_SIGNALS = ("SIGTERM", "SIGHUP")


@contextmanager
def _clean_when_killed() -> Iterator[None]:
    """`timeout 50 quadfix ...` left the temporary directory behind. Remove it, then die
    of the same signal. An exception instead could be caught by the target running."""
    owner = os.getpid()

    def on_kill(signum, _frame):
        if os.getpid() == owner:  # a target's forked child does not own them
            for caller in _CALLERS:
                shutil.rmtree(caller.scratch, ignore_errors=True)
        signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)

    present = [getattr(signal, name) for name in KILLING_SIGNALS if hasattr(signal, name)]
    on_main = threading.current_thread() is threading.main_thread()
    # a handler set by the caller, or by an outer sandboxed_calls, stays
    replaced = [s for s in present if on_main and signal.getsignal(s) is signal.SIG_DFL]
    for sig in replaced:
        signal.signal(sig, on_kill)
    try:
        yield
    finally:
        for sig in replaced:
            signal.signal(sig, signal.SIG_DFL)


def _dup_onto_stdin(fd: int | None) -> None:
    if fd is not None:
        os.dup2(fd, STDIO_FDS[0])


def _empty_stdin() -> tuple[int | None, int | None]:
    """(copy of fd 0, copy of /dev/null); fd 0 itself still names the caller's stdin."""
    if not _is_open(STDIO_FDS[0]):
        return None, None
    with open(os.devnull, "rb") as null:
        return _private_dup(STDIO_FDS[0]), _private_dup(null.fileno())


@contextmanager
def sandboxed_calls() -> Iterator[None]:
    """Run the block, which calls user code on made-up inputs, in an empty temporary
    directory with an empty stdin: `open(path, "w")` or `os.remove(path)` on a guessed
    "a" hit the user's files, `input()` or `open(0)` waited on the terminal. A backstop,
    not a sandbox proper: absolute paths still reach everything."""
    try:
        home = os.getcwd()
    except FileNotFoundError:  # deleted under us: no file to protect, none to return to
        yield
        return

    # a target may have changed the directory's permissions
    with (
        _clean_when_killed(),
        tempfile.TemporaryDirectory(prefix="quadfix-", ignore_cleanup_errors=True) as scratch,
    ):
        caller = _Caller(home, scratch, *_empty_stdin())
        _CALLERS.append(caller)
        try:
            os.chdir(scratch)
            _dup_onto_stdin(caller.empty)
            yield
        finally:
            _CALLERS.pop()
            _dup_onto_stdin(caller.stdin)
            for fd in (caller.stdin, caller.empty):
                if fd is not None:
                    os.close(fd)
            os.chdir(home)


@contextmanager
def as_caller() -> Iterator[None]:
    """Inside sandboxed_calls, run the block with the caller's directory and stdin: for
    imports and output files. An `os.chdir` in the block does not outlive it."""
    if not _CALLERS:
        yield
        return

    caller = _CALLERS[-1]
    os.chdir(caller.home)
    _dup_onto_stdin(caller.stdin)
    try:
        yield
    finally:
        _dup_onto_stdin(caller.empty)
        os.makedirs(caller.scratch, exist_ok=True)  # a target may have removed it
        os.chdir(caller.scratch)


def _no_trace(_frame, _event, _arg) -> None:
    """A tracer that traces nothing (see held_tracer)."""


@contextmanager
def held_tracer() -> Iterator[None]:
    """Keep tracing on across many trace_run calls. From 3.12 the interpreter counts
    each switch between off and on and refuses after 2**24 (OverflowError: events
    set too many times), two per call; one tracer for another is no switch, and 40
    times cheaper. trace_run still installs its own tracer for each call."""
    if sys.gettrace() is not None:
        yield
        return
    try:
        sys.settrace(_no_trace)
        yield
    finally:
        sys.settrace(None)


def trace_run(
    fn: Callable,
    args: tuple,
    budget: int | None = None,
    seconds: float | None = None,
    memory: int | None = None,
):
    """Run fn under a line tracer that counts lines executed in ACL-compiled or
    tracked code. Returns (behaviour, line_count); aborts past `budget` lines,
    `seconds` of wall clock (default CALL_SECONDS) or `memory` bytes of address
    space (default CALL_MEMORY) with behaviour ("unknown", ...): the abort is no
    answer, and equals nothing."""
    count = 0

    def tracer(frame, event, _arg):
        nonlocal count
        name = frame.f_code.co_filename
        if not (name.startswith("<acl:") or name in TRACKED_FILES):
            return None
        if event == "line":
            count += 1
            if budget is not None and count > budget:
                raise BudgetExceeded(f"more than {budget} lines")
        return tracer

    args = copy_args(args)
    stdio = save_stdio()  # before the tracer: the guard's frames stay untraced
    prev = sys.gettrace()
    try:
        # inside the try: an alarm handled as settrace returns still restores prev
        sys.settrace(tracer)
        with wall_clock(seconds), memory_cap(memory):
            result = ("ok", fn(*args))
    except BudgetExceeded:
        result = (UNKNOWN, "BudgetExceeded")
    except MemoryError:
        result = (UNKNOWN, "MemoryError")
    except CALL_ERRORS as exc:
        reraise_abort(exc)
        result = ("raise", type(exc).__name__)
    finally:
        try:
            sys.settrace(prev)
        finally:
            # nested: an alarm handled as settrace(prev) returns still gives back stdio
            restore_stdio(stdio)
    return result, count


@dataclass
class TargetFunction:
    qualname: str
    node: Any  # tree-sitter Node: the bindings ship no type stubs
    in_class: bool
    module_level: bool
    receivers: int = 0  # leading self/cls parameters its body ignores
    columns: dict[int, str] = field(default_factory=dict)  # views.item_columns
    constants: list = field(default_factory=list)  # its own ints and texts


def _comment_text(node) -> str:
    return ts_text(node).lstrip("#").strip()


def suppression_reason(node) -> str | None:
    """The reason given by a `# quadfix false positive: REASON` comment in the
    node's own body (nested defs excluded), or None when there is no such comment.
    The reason runs on through the comment lines that directly follow the tag;
    it is empty when the tag has no text."""
    # quadfix false positive: reports O(n^2) for the nested loops, but the inner loop only runs
    # for the first tagged comment, which then returns: one linear pass over the comments.
    comments = [n for n in own_walk(node) if n.type == "comment"]
    for i, tagged in enumerate(comments):
        text = _comment_text(tagged)
        if not text.startswith(SUPPRESS_TAG):
            continue
        reason = [text[len(SUPPRESS_TAG) :].strip()]
        last = tagged
        for follow in itertools.islice(comments, i + 1, None):
            if follow.start_point[0] != last.end_point[0] + 1:
                break
            reason.append(_comment_text(follow))
            last = follow
        return " ".join(part for part in reason if part)
    return None


def discover_functions(tree) -> list[TargetFunction]:
    """Every function/method, with a qualified name, plus <module> if the
    top-level code itself contains loops."""
    # quadfix false positive: reports O(n^2) for the nested loops, but the stack visits each
    # child once and the final any() walks each top-level statement's own subtree once, so the work
    # is linear in the tree.
    found = []
    # Explicit stack instead of recursion, so a deeply nested expression cannot
    # overflow the interpreter stack. Items are blocks to visit or functions to
    # emit; children go on reversed, so functions come out in source order.
    stack: list[TargetFunction | tuple] = [(tree.root_node, "", False, True)]

    def visit(node, prefix, in_class, top):
        # schedule one block's children; nothing here recurses
        for child in reversed(node.named_children):
            inner = child
            if child.type == "decorated_definition":
                inner = child.child_by_field_name("definition")
            if inner is None:
                continue
            if inner.type == "function_definition":
                name = ts_text(inner.child_by_field_name("name"))
                q = f"{prefix}{name}"
                stack.append((inner.child_by_field_name("body"), q + ".", False, False))
                stack.append(TargetFunction(q, inner, in_class, top))
            elif inner.type == "class_definition":
                name = ts_text(inner.child_by_field_name("name"))
                stack.append((inner.child_by_field_name("body"), f"{prefix}{name}.", True, False))
            elif inner.type not in COMPREHENSIONS:
                stack.append((inner, prefix, in_class, top))

    while stack:
        item = stack.pop()
        if isinstance(item, TargetFunction):
            found.append(item)
        else:
            visit(*item)

    root = tree.root_node
    if any(
        n.type in {"for_statement", "while_statement"} | COMPREHENSIONS
        for c in root.named_children
        if c.type not in DEF_TYPES
        for n in own_walk(c)
    ):
        found.insert(0, TargetFunction("<module>", root, False, True))
    return found


MAX_PARSE_ERRORS = 20  # the first few are enough to explain a syntax error


def parse_errors(tree) -> list[str]:
    errors = []
    for n in ts_walk(tree.root_node):
        if n.type == "ERROR" or n.is_missing:
            what = f"missing {n.type!r}" if n.is_missing else "unparsable code"
            errors.append(f"line {line_of(n)}: {what}")
    return errors[:MAX_PARSE_ERRORS]


_TARGET_IDS = itertools.count()
PACKAGE_MARKER = "__init__.py"


def _package_of(directory: str) -> tuple[str, str] | None:
    """Dotted package of a directory holding __init__.py, and the directory to
    put on sys.path so it imports: /r/pkg/sub -> ("pkg.sub", "/r"). None
    outside a package. Lets `from .x import y` resolve under --run."""
    import os

    parts: list[str] = []
    while os.path.isfile(os.path.join(directory, PACKAGE_MARKER)):
        name = os.path.basename(directory)
        if not name.isidentifier():
            break
        parts.append(name)
        directory = os.path.dirname(directory)
    if not parts:
        return None
    return ".".join(reversed(parts)), directory


@as_caller()
def load_target(
    path: str,
    src: str,
    budget: int | None = None,
    seconds: float | None = None,
    origin: str | None = None,
):
    """Import the program as a module (not as __main__) and return its namespace.
    Its top-level code runs under trace_run: a runaway raises BudgetExceeded.
    `origin` is the file whose imports resolve, when `path` is a rewritten copy of it."""
    # quadfix false positive: reports O(n^2) for the sys.path.remove loop, but `added` holds
    # at most two directories.
    import os
    import types

    TRACKED_FILES.add(path)
    # One name per load: a caller's own `acl_target` or an earlier target
    # keeps its sys.modules entry.
    name = f"acl_target_{next(_TARGET_IDS)}"
    while name in sys.modules:
        name = f"acl_target_{next(_TARGET_IDS)}"
    module = types.ModuleType(name)
    # absolute, as Python's own: the calls run in another directory (sandboxed_calls)
    module.__file__ = path if path.startswith("<") else os.path.abspath(path)
    # dataclasses, typing.get_type_hints and pickle look the defining module
    # up in sys.modules; without this `@dataclass` under `from __future__
    # import annotations` fails to import.
    sys.modules[name] = module
    home = origin or path  # /out/air.py rewritten from src/quadfix/air.py -> the latter
    directory = os.path.dirname(os.path.abspath(home)) if not home.startswith("<") else os.getcwd()
    # A file inside a package imports relative to it: set __package__ and put
    # the package root on sys.path (src/quadfix/air.py -> "quadfix", "src").
    package = None if home.startswith("<") else _package_of(directory)
    if package:
        module.__package__ = package[0]
    added = [
        d for d in dict.fromkeys([directory, package and package[1]]) if d and d not in sys.path
    ]
    sys.path[:0] = added
    # Its own argv, kept for the later calls: with quadfix's, a script that writes to
    # sys.argv[1] overwrites the file under analysis.
    argv, sys.argv = sys.argv, [path]
    try:
        _run_module(compile(src, path, "exec"), module.__dict__, budget, seconds)
    except BaseException:
        sys.argv = argv
        del sys.modules[name]
        for d in added:
            sys.path.remove(d)
        raise
    return module.__dict__


def _run_module(code, namespace: dict, budget: int | None, seconds: float | None) -> None:
    """Run module code under trace_run, re-raising its own error with message
    intact; an abort raises BudgetExceeded (e.g. `while True: pass` at top level)."""
    failure: list[BaseException] = []

    def run() -> None:
        try:
            exec(code, namespace)  # noqa: S102 - opt-in --run
        except CALL_ERRORS as exc:  # `sys.exit()` at import too: never a half-run module
            reraise_abort(exc)
            failure.append(exc)
            raise

    behaviour, _ = trace_run(run, (), budget, seconds)
    if failure:
        raise failure[0]
    if is_unknown(behaviour):
        raise BudgetExceeded(f"top-level code over {budget} lines or the time limit")


def required_arity(fn: Callable) -> int | None:
    try:
        params = inspect.signature(fn).parameters.values()
    except (TypeError, ValueError):
        return None
    if any(p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD) for p in params):
        return None
    return sum(
        1
        for p in params
        if p.default is p.empty and p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)
    )
