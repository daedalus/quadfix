"""Bounded equivalence proofs with Z3 (optional dependency)."""

from __future__ import annotations

import argparse
import ctypes
import inspect
import math
import sys
import time
from collections import deque
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from .cache import cache_result, cache_session
from .common import CALL_ERRORS, HarnessAbort, reraise_abort, run_safe, same_behaviour
from .paths import expand_paths
from .specs import SPECS, ProofDomain
from .targets import BudgetExceeded, load_target, required_arity

# ============================================================================
# 10. Bounded equivalence proofs with Z3 (--prove; optional dependency)
# ============================================================================
#
# Testing checks a few thousand inputs drawn from tiny alphabets. A proof here
# covers EVERY integer list up to a length bound: the unmodified Python
# functions run on proxy integers backed by Z3 terms, and every branch on a
# symbolic comparison is explored by re-execution with a decision prefix (the
# technique CrossHair uses). At each path's end Z3 is asked whether the two
# behaviours can differ; "unsat" on every path is a proof for that length.
#
# Supported: int arithmetic (+, -, *, unary -, abs), comparisons, ints stored in
# lists/tuples/deques/heaps, min/max/sorted (they only compare). Anything that
# needs a concrete value (hashing into a set/dict, indexing with a value, //, %,
# str(), float) stops the proof as "unsupported" instead of guessing.

z3: Any = None  # imported on first use: z3-solver is only needed for --prove


def require_z3():
    global z3
    if z3 is None:
        try:
            import z3 as _z3
        except ImportError:
            print("quadfix: --prove needs Z3: pip install z3-solver", file=sys.stderr)
            raise SystemExit(2)
        z3 = _z3
    return z3


class SymbolicUnsupported(BaseException):
    """The program needs a concrete value. BaseException so that a target's
    own `except Exception` cannot swallow it."""


class ProofTimeout(HarnessAbort):
    pass


class _PathContext:
    """One execution: replays a decision prefix, then explores new branches."""

    def __init__(self, prefix, assumptions, deadline):
        self.prefix = prefix
        self.decisions: list[bool] = []
        self.pending: list[list[bool]] = []
        self.deadline = deadline
        self.solver = z3.Solver()
        self.solver.add(*assumptions)

    def branch(self, cond) -> bool:
        if time.perf_counter() > self.deadline:
            raise ProofTimeout()
        k = len(self.decisions)
        if k < len(self.prefix):
            take = self.prefix[k]
        else:
            feasible = {}
            for side in (True, False):
                self.solver.push()
                self.solver.add(cond if side else z3.Not(cond))
                # only unsat rules a side out: unknown may still be reachable,
                # and dropping it would let an unproven path count as proved
                feasible[side] = self.solver.check() != z3.unsat
                self.solver.pop()
            if feasible[True] and feasible[False]:
                self.pending.append(self.decisions + [False])
                take = True
            else:
                take = feasible[True]
        self.decisions.append(take)
        self.solver.add(cond if take else z3.Not(cond))
        return take


_PATH: _PathContext | None = None


def _lift(v):
    if isinstance(v, SymInt):
        return v.e
    if isinstance(v, bool):
        return z3.IntVal(int(v))
    if isinstance(v, int):
        return z3.IntVal(v)
    raise SymbolicUnsupported(f"mixing a symbolic int with {type(v).__name__}")


class SymBool:
    def __init__(self, e):
        self.e = e

    def __bool__(self):
        return _PATH.branch(self.e)


def _unsupported(what):
    def method(self, *_args):
        raise SymbolicUnsupported(what)

    return method


class SymInt:
    """An int whose value is a Z3 term. Arithmetic stays symbolic; using it as a
    condition forks the path."""

    __slots__ = ("e",)

    def __init__(self, e):
        self.e = e

    # isinstance(x, int) holds, so int-only guards take their int path under
    # proof instead of silently proving the fallback. type(x) is still SymInt.
    @property
    def __class__(self):
        return int

    def _arith(self, other, op):
        if not isinstance(other, (SymInt, int)):
            if isinstance(other, float):
                raise SymbolicUnsupported("int/float arithmetic")
            return NotImplemented
        return SymInt(op(self.e, _lift(other)))

    def _cmp(self, other, op):
        if isinstance(other, float):
            if math.isinf(other):
                # every integer is below +inf and above -inf: no branch needed
                return op(0, 1 if other > 0 else -1)
            if other.is_integer():
                return SymBool(op(self.e, z3.IntVal(int(other))))
            raise SymbolicUnsupported("comparing a symbolic int with a non-integral float")
        if not isinstance(other, (SymInt, int)):
            return NotImplemented
        return SymBool(op(self.e, _lift(other)))

    __add__ = lambda s, o: s._arith(o, lambda a, b: a + b)
    __radd__ = lambda s, o: s._arith(o, lambda a, b: b + a)
    __sub__ = lambda s, o: s._arith(o, lambda a, b: a - b)
    __rsub__ = lambda s, o: s._arith(o, lambda a, b: b - a)
    __mul__ = lambda s, o: s._arith(o, lambda a, b: a * b)
    __rmul__ = lambda s, o: s._arith(o, lambda a, b: b * a)
    __neg__ = lambda s: SymInt(-s.e)
    __pos__ = lambda s: s
    __abs__ = lambda s: SymInt(z3.If(s.e >= 0, s.e, -s.e))
    __lt__ = lambda s, o: s._cmp(o, lambda a, b: a < b)
    __le__ = lambda s, o: s._cmp(o, lambda a, b: a <= b)
    __gt__ = lambda s, o: s._cmp(o, lambda a, b: a > b)
    __ge__ = lambda s, o: s._cmp(o, lambda a, b: a >= b)

    def __eq__(self, other):
        if isinstance(other, float) and other.is_integer():
            other = int(other)
        if isinstance(other, (SymInt, int)):
            return SymBool(self.e == _lift(other))
        if isinstance(other, float):
            if math.isinf(other) or math.isnan(other):
                return False
            raise SymbolicUnsupported("comparing a symbolic int with a non-integral float")
        return NotImplemented  # let the other type answer (e.g. a container)

    def __ne__(self, other):
        result = self.__eq__(other)
        return SymBool(z3.Not(result.e)) if isinstance(result, SymBool) else not result

    def __bool__(self):
        return _PATH.branch(self.e != 0)

    def __repr__(self):
        return f"SymInt({self.e})"

    __hash__ = _unsupported("hashing a symbolic value (set/dict key)")
    __index__ = _unsupported("using a symbolic value as an index or length")
    __int__ = _unsupported("int() of a symbolic value")
    __float__ = _unsupported("float() of a symbolic value")
    __str__ = _unsupported("str() of a symbolic value")
    __format__ = _unsupported("formatting a symbolic value")
    __round__ = _unsupported("round() of a symbolic value")


# Shifts: Python defines n << k == n * 2**k and n >> k == n // 2**k for k >= 0
# (and raises ValueError for k < 0). For a *concrete* non-negative k both lower
# cleanly to Z3 Int arithmetic: multiplication by a literal, and floor division
# by a literal (Z3's `/` on Int is SMT-LIB floor division, matching Python's //).
# A *symbolic* k would need 2**k, which is nonlinear and out of scope, so it
# stays unsupported. The reflected variants only fire when the left operand is
# not a SymInt (e.g. `1 << n`); there the shift amount is symbolic, so they stay
# unsupported too.
def _lshift(self, other):
    if isinstance(other, SymInt):
        raise SymbolicUnsupported("lshift by a symbolic amount (2 ** k is nonlinear)")
    if not isinstance(other, int):
        return NotImplemented
    if other < 0:
        raise SymbolicUnsupported("lshift by a negative amount (Python raises ValueError)")
    return SymInt(self.e * z3.IntVal(1 << other))


def _rshift(self, other):
    if isinstance(other, SymInt):
        raise SymbolicUnsupported("rshift by a symbolic amount (2 ** k is nonlinear)")
    if not isinstance(other, int):
        return NotImplemented
    if other < 0:
        raise SymbolicUnsupported("rshift by a negative amount (Python raises ValueError)")
    # Z3's `/` on Int is floor division (rounds toward -inf), matching Python's //.
    return SymInt(self.e / z3.IntVal(1 << other))


SymInt.__lshift__ = _lshift
SymInt.__rshift__ = _rshift
del _lshift
del _rshift


for _name in (
    "floordiv",
    "rfloordiv",
    "mod",
    "rmod",
    "truediv",
    "rtruediv",
    "pow",
    "rpow",
    "rlshift",
    "rrshift",
    "and",
    "rand",
    "or",
    "ror",
    "xor",
    "rxor",
    "divmod",
    "rdivmod",
    "invert",
):
    setattr(SymInt, f"__{_name}__", _unsupported(f"operator {_name} on a symbolic int"))
del _name


def _differ(x, y):
    """Z3 formula: x and y are observably different results."""
    if (
        isinstance(x, (SymInt, int))
        and isinstance(y, (SymInt, int))
        and not (isinstance(x, bool) ^ isinstance(y, bool))
    ):
        return _lift(x) != _lift(y)
    if isinstance(x, (list, tuple, deque)) and isinstance(y, (list, tuple, deque)):
        if type(x) is not type(y) or len(x) != len(y):
            return z3.BoolVal(True)
        return z3.Or([_differ(a, b) for a, b in zip(x, y)]) if len(x) else z3.BoolVal(False)
    if isinstance(x, (SymInt,)) or isinstance(y, (SymInt,)):
        return z3.BoolVal(True)  # symbolic int vs None/str/...
    try:
        return z3.BoolVal(bool(x != y))
    except Exception:  # noqa: BLE001
        return z3.BoolVal(True)


def _expired(deadline: float) -> bool:
    """Past the deadline: the alarm may have fired inside z3, where ctypes turns
    ProofTimeout into ArgumentError and leaves half-built objects
    (AttributeError: no attribute 'ctx'). Nothing seen after it is evidence."""
    return time.perf_counter() >= deadline


def _reraise_early(exc: BaseException, deadline: float) -> None:
    """The alarm inside a z3 call (solver.add) surfaces as ArgumentError or a
    half-built object's AttributeError: a timeout only past the deadline."""
    if not isinstance(exc, ProofTimeout) and not _expired(deadline):
        raise exc


def _observe(fn, args):
    try:
        return ("ok", fn(*args))
    except (SymbolicUnsupported, ProofTimeout):
        raise
    except RecursionError:
        raise SymbolicUnsupported("recursion too deep under symbolic execution")
    except CALL_ERRORS as exc:  # exceptions are behaviour, `sys.exit()` included
        reraise_abort(exc)
        if _expired(_PATH.deadline):
            raise ProofTimeout() from exc
        return ("raise", type(exc).__name__)


def _behaviours_differ(r1, r2):
    if r1[0] != r2[0]:
        return z3.BoolVal(True)
    if r1[0] == "raise":
        return z3.BoolVal(r1[1] != r2[1])
    return _differ(r1[1], r2[1])


class _Alarm:
    """Wall-clock guard for loops that never branch on a symbolic value."""

    def __init__(self, deadline):
        self.deadline = deadline
        self.old = None

    def __enter__(self):
        import signal

        if hasattr(signal, "setitimer") and threading_main_thread():

            def handler(_sig, _frame):
                # ITIMER_REAL and perf_counter are different clocks: never
                # raise before _expired() agrees, or a wrapped timeout reads
                # as behaviour. Example: 0.4 ms early re-arms for 0.4 ms.
                left = self.deadline - time.perf_counter()
                if left > 0:
                    signal.setitimer(signal.ITIMER_REAL, left)
                    return
                raise ProofTimeout()

            self.old = signal.signal(signal.SIGALRM, handler)
            signal.setitimer(signal.ITIMER_REAL, max(0.01, self.deadline - time.perf_counter()))
        return self

    def __exit__(self, *_exc):
        import signal

        if self.old is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, self.old)
        return False


def threading_main_thread() -> bool:
    import threading

    return threading.current_thread() is threading.main_thread()


@dataclass
class Proof:
    status: str  # proved | partial | counterexample | unsupported | timeout
    max_n: int
    proved_up_to: int = -1  # largest length fully proved
    paths: int = 0
    seconds: float = 0.0
    counterexample: list | None = None
    outputs: tuple | None = None  # behaviour of each function on the counterexample
    reason: str = ""
    int_arg: bool = False  # one integer argument, not a list: every integer

    def summary(self) -> str:
        cost = f"[{self.paths} paths, {self.seconds:.1f}s]"
        upto = (
            (
                "every integer"
                if self.int_arg
                else f"every integer list of length <= {self.proved_up_to}"
            )
            if self.proved_up_to >= 0
            else ("nothing" if self.int_arg else "no length")
        )
        if self.status == "proved":
            return f"EQUIVALENT for {upto} {cost}"
        if self.status == "partial":
            return f"EQUIVALENT for {upto}; stopped before {self.max_n} ({self.reason}) {cost}"
        if self.status == "counterexample":
            shown = ", ".join(repr(a) for a in self.counterexample)
            a, b = self.outputs
            return f"COUNTEREXAMPLE f({shown}): {_show_behaviour(a)} vs {_show_behaviour(b)} {cost}"
        if self.status == "unsupported":
            return (
                f"not provable here: {self.reason}"
                + (f" (EQUIVALENT for {upto} before that)" if self.proved_up_to >= 1 else "")
                + f" {cost}"
            )
        return f"timed out before proving anything {cost}"

    def as_dict(self) -> dict:
        return dict(
            status=self.status,
            max_n=self.max_n,
            proved_up_to=self.proved_up_to,
            paths=self.paths,
            seconds=round(self.seconds, 2),
            counterexample=self.counterexample,
            outputs=[_show_behaviour(o) for o in self.outputs] if self.outputs else None,
            reason=self.reason,
            summary=self.summary(),
        )


def _show_behaviour(b) -> str:
    return repr(b[1]) if b[0] == "ok" else f"raises {b[1]}"


def _counterexample(model, xs: list, k) -> list:
    """Concrete [values] (+ [k]) from a model; a symbolic target is evaluated."""
    values = [model.eval(x.e, model_completion=True).as_long() for x in xs]
    if isinstance(k, list):
        k = [model.eval(y.e, model_completion=True).as_long() for y in k]
    if isinstance(k, SymInt):
        k = model.eval(k.e, model_completion=True).as_long()
    return [values] + ([k] if k is not None else [])


def _concrete(v, model):
    """v with every SymInt replaced by its value in model: [a0, 3] -> [5, 3]."""
    if isinstance(v, SymInt):
        return model.eval(v.e, model_completion=True).as_long()
    if isinstance(v, (list, tuple)):
        return type(v)(_concrete(x, model) for x in v)
    return v


def _check_raises(pairs, args, solver) -> None:
    """A raise seen under symbolic execution must also happen concretely, on an
    input that takes the same path: Fraction(SymInt) raises TypeError where
    Fraction(0) does not, and two such raises would compare equal, vacuously."""
    if all(r[0] != "raise" for _fn, r in pairs):
        return
    if solver.check() != z3.sat:
        raise SymbolicUnsupported("a raising path could not be checked concretely")
    concrete = _concrete(args(), solver.model())
    for fn, r in pairs:
        if r[0] == "raise" and not same_behaviour(run_safe(fn, concrete), r):
            name = getattr(fn, "__name__", "function")
            raise SymbolicUnsupported(f"{name} raises {r[1]} only under symbolic execution")


def _explore(f, g, args, assumptions, deadline, proof):
    """Run f and g on args() under every decision path (the technique
    CrossHair uses); return the model of a behaviour that differs, or None
    when none can. The counterexample itself is extracted by the caller, whose
    domain knows the shape of the arguments."""
    # quadfix false positive: reports O(n^2) for _check_raises inside the loop, but it compares one
    # pair of results per decision path: linear in the paths.
    global _PATH
    todo = [[]]
    while todo:
        _PATH = _PathContext(todo.pop(), assumptions, deadline)
        r1 = _observe(f, args())
        r2 = _observe(g, args())
        todo.extend(_PATH.pending)
        proof.paths += 1
        _check_raises(((f, r1), (g, r2)), args, _PATH.solver)
        _PATH.solver.add(_behaviours_differ(r1, r2))
        if _PATH.solver.check() == z3.sat:
            if _expired(deadline):
                raise ProofTimeout()  # the difference may come from the alarm
            model = _PATH.solver.model()
            _PATH = None
            return model
    return None


def _second_args(domain: ProofDomain, n: int, target):
    """What the second argument ranges over: a window k in 1..n+1, a symbolic
    target, or one symbolic list of each length 0..n; (None,) when absent."""
    # quadfix false positive: reports O(n^2), but the rows are the bounded proof's
    # own enumeration: every list of each length up to max_n, by design.
    if domain.with_list:
        return [[SymInt(z3.Int(f"b{j}")) for j in range(m)] for m in range(n + 1)]
    return range(1, n + 2) if domain.with_k else (target,)


def proof_g(k):
    # g for the with_funcs domain: rows of width 0, 1 and 2, empty rows included
    return k + (k % 3)


def proof_f(k, j):
    # f for the with_funcs domain: distinct, nonzero off the diagonal
    return (j - k) * (k + 1)


PROOF_FUNCS = (proof_g, proof_f)  # the (g, f) callables after the symbolic integer


def proof_funcs(domain: ProofDomain) -> tuple:
    """The (g, f) callables the with_funcs domain fills in after the integer."""
    return PROOF_FUNCS if domain.with_funcs else ()


def _record_counterexample(proof: Proof, f: Callable, g: Callable, cex: list) -> None:
    """Mark the proof refuted by cex, with both sides' behaviour on it."""
    outputs = (run_safe(f, tuple(cex)), run_safe(g, tuple(cex)))
    if same_behaviour(*outputs):
        # the difference came from symbolic execution alone: no counterexample
        raise SymbolicUnsupported("the symbolic difference does not show on the concrete input")
    proof.status = "counterexample"
    proof.counterexample = cex
    proof.outputs = outputs


def supplied_arity(domain: ProofDomain) -> int:
    """How many arguments the domain passes: the integer and its (g, f), or the
    list and its window, target or second list."""
    if domain.with_int:
        return 1 + len(proof_funcs(domain))
    return 1 + (domain.with_k or domain.with_target or domain.with_list)


def _arity_mismatch(f: Callable, g: Callable, supplied: int) -> str | None:
    """Why f or g cannot take `supplied` positional arguments, or None. A call that
    cannot bind raises TypeError on both sides: equal, vacuously."""
    for fn in (f, g):
        try:
            inspect.signature(fn).bind(*range(supplied))
        except TypeError:
            name = getattr(fn, "__name__", "function")
            return f"{name} does not take the domain's {supplied} argument(s)"
        except ValueError:
            continue  # no signature (a builtin): let the call decide
    return None


def _prove_int(f, g, domain: ProofDomain, max_n: int, deadline: float, proof: Proof) -> None:
    """One symbolic integer: every integer at once, no lengths to enumerate;
    max_n only bounds what a report shows. with_funcs fills the (g, f)
    callables in after it."""
    n = SymInt(z3.Int("n"))
    tail = proof_funcs(domain)
    model = _explore(f, g, lambda: (n, *tail), [], deadline, proof)
    if model is not None:
        cex = [model.eval(n.e, model_completion=True).as_long(), *tail]
        _record_counterexample(proof, f, g, cex)
        return
    proof.proved_up_to = max_n


def _prove_lists(f, g, domain: ProofDomain, max_n: int, deadline: float, proof: Proof) -> None:
    """Every integer list of length 0..max_n, with its second argument if any;
    stops at the first counterexample."""
    # quadfix false positive: reports O(n*max_n), but the loop over lengths is the
    # bounded proof itself: every input list up to max_n, by design.
    for n in range(max_n + 1):
        xs = [SymInt(z3.Int(f"a{i}")) for i in range(n)]
        assumptions = [x.e >= 0 for x in xs] if domain.nonneg else []
        # window: k enumerated 1..n+1; target: one symbolic integer
        target = SymInt(z3.Int("t")) if domain.with_target else None
        for k in _second_args(domain, n, target):

            def args():
                if k is None:
                    return (list(xs),)
                return (list(xs), list(k) if isinstance(k, list) else k)

            model = _explore(f, g, args, assumptions, deadline, proof)
            if model is not None:
                _record_counterexample(proof, f, g, _counterexample(model, xs, k))
                return
        proof.proved_up_to = n


PROOF_FINAL = frozenset({"proved", "counterexample", "unsupported"})
# partial and timeout depend on the clock: never cached (a --cache hit is a result)


def _completed(proof) -> bool:
    """Only a finished proof is kept; a partial or timed-out one is redone."""
    return proof.status in PROOF_FINAL


@cache_result(keep=_completed)
def prove_equivalent(
    f: Callable, g: Callable, domain: ProofDomain, max_n: int, timeout: float = 60.0
) -> Proof:
    """Prove f and g behave identically (same result, or same exception type) on
    every list of integers of length <= max_n (and every k in 1..n+1 when the
    domain has a window argument, or every integer target when it has a target
    argument), or on one symbolic integer argument when domain.with_int (with
    the domain's (g, f) callables trailing it when domain.with_funcs), or
    return the smallest counterexample. With --cache, a completed proof is kept
    by the two functions' hashes, the domain and max_n."""
    require_z3()
    if max_n < 0:
        # no length is checked, so nothing can be proved
        raise ValueError(f"max_n must be >= 0, got {max_n}")
    return _prove_equivalent(f, g, domain, max_n, timeout)


def _prove_equivalent(
    f: Callable, g: Callable, domain: ProofDomain, max_n: int, timeout: float
) -> Proof:
    global _PATH
    start = time.perf_counter()
    deadline = start + timeout
    proof = Proof("proved", max_n, int_arg=domain.with_int)
    if domain.nested:
        # integer lists make both sides raise on every non-empty input: equal, vacuously
        proof.status = "unsupported"
        proof.reason = (
            "the input is a list of lists or strings; the prover only ranges over integer lists"
        )
        proof.proved_up_to = -1
        return proof
    mismatch = _arity_mismatch(f, g, supplied_arity(domain))
    if mismatch:
        # the domain fills too few or too many arguments: both sides raise TypeError
        proof.status, proof.reason, proof.proved_up_to = "unsupported", mismatch, -1
        return proof
    try:
        with _Alarm(deadline):
            prove = _prove_int if domain.with_int else _prove_lists
            prove(f, g, domain, max_n, deadline, proof)
    except SymbolicUnsupported as exc:
        proof.status, proof.reason = "unsupported", str(exc)
    except (ProofTimeout, ctypes.ArgumentError, AttributeError) as exc:
        _reraise_early(exc, deadline)
        proof.status = "partial" if proof.proved_up_to >= 0 else "timeout"
        proof.reason = f"time limit {timeout:g}s"
    finally:
        _PATH = None
        proof.seconds = time.perf_counter() - start
    return proof


def domain_for(spec_name: str | None, fn: Callable, nonneg: bool = False) -> ProofDomain:
    if spec_name:
        return SPECS[spec_name].proof_domain
    return ProofDomain(with_k=required_arity(fn) == 2, nonneg=nonneg)


PROVE_EXIT = {"proved": 0, "counterexample": 1}
EXIT_INCONCLUSIVE = 3
EXIT_USAGE = 2
EXIT_PRIORITY = (EXIT_USAGE, 1, EXIT_INCONCLUSIVE, 0)  # the worst status wins across files


def _prove_file(path: str, opts, many: bool) -> tuple[int | None, dict | None]:
    """(exit status, report) for one file; (None, None) when a file of several lacks the
    functions, which is skipped rather than an error."""
    try:
        with open(path, encoding="utf-8") as fh:
            src = fh.read()
    except (OSError, UnicodeDecodeError) as exc:
        print(f"quadfix: cannot read {path}: {exc}", file=sys.stderr)
        return EXIT_USAGE, None
    try:
        # the target's top-level code is user code: keep it line- and time-budgeted
        namespace = load_target(path, src, None, opts.timeout)
    except SystemExit as exc:
        # sys.exit() at import is neither proved nor a counterexample
        print(f"quadfix: loading {path} exited ({exc.code})", file=sys.stderr)
        return EXIT_USAGE, None
    except CALL_ERRORS as exc:
        if not isinstance(exc, BudgetExceeded):
            reraise_abort(exc)
        print(f"quadfix: cannot load {path}: {type(exc).__name__}: {exc}", file=sys.stderr)
        return EXIT_USAGE, None
    fns = []
    for name in (opts.first, opts.second):
        fn = namespace.get(name)
        if inspect.isfunction(fn):
            fns.append(fn)
            continue
        if many:
            print(f"{path}: skipped ({name} is not a module-level function)", file=sys.stderr)
            return None, None
        print(f"quadfix: {name} is not a module-level function in {path}", file=sys.stderr)
        return EXIT_USAGE, None
    arities = [required_arity(f) for f in fns]
    if arities[0] != arities[1] or arities[0] not in (1, 2):
        print(
            f"quadfix: both functions must take (list) or (list, k) as required "
            f"parameters; found {arities[0]} and {arities[1]}",
            file=sys.stderr,
        )
        return EXIT_USAGE, None
    proof = prove_equivalent(
        fns[0], fns[1], domain_for(None, fns[0], opts.nonneg), opts.max_len, opts.timeout
    )
    if not opts.json:
        label = f"{path}: " if many else ""
        print(f"{label}{opts.first} vs {opts.second}: {proof.summary()}")
    return PROVE_EXIT.get(proof.status, EXIT_INCONCLUSIVE), dict(file=path, **proof.as_dict())


def _nonneg_int(text: str) -> int:
    value = int(text)
    if value < 0:
        raise argparse.ArgumentTypeError(f"must be >= 0, got {value}")
    return value


def run_prove(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        prog="quadfix prove",
        description="Prove two functions of a Python file equivalent on every "
        "integer list up to a length bound (Z3), or find the "
        "smallest counterexample. A second parameter is treated as "
        "a window size k and enumerated over 1..n+1. Several files "
        "(globs, directories) are proved one by one; files without "
        "both functions are skipped.",
    )
    parser.add_argument(
        "files",
        nargs="+",
        metavar="FILE",
        help="Python file, glob (quoted, ** recurses) or directory (its top-level code is executed)",
    )
    parser.add_argument("first", help="module-level function name")
    parser.add_argument("second", help="module-level function name")
    parser.add_argument(
        "-n",
        "--max-len",
        type=_nonneg_int,
        default=5,
        help="prove for every list length up to this (default 5)",
    )
    parser.add_argument("--nonneg", action="store_true", help="restrict list values to >= 0")
    parser.add_argument("--timeout", type=float, default=60.0, help="seconds")
    parser.add_argument(
        "--cache",
        action="store_true",
        help="reuse completed proofs from .cache/quadfix/cache.pkl under the current "
        "directory (unpickled: trusted input, like the analyzed program)",
    )
    parser.add_argument("--json", action="store_true")
    opts = parser.parse_args(argv)
    require_z3()
    expansion = expand_paths(opts.files)
    for pattern in expansion.unmatched:
        print(f"quadfix: no files match {pattern}", file=sys.stderr)
    many = len(opts.files) > 1 or expansion.paths != opts.files
    statuses = [EXIT_USAGE] if expansion.unmatched or not expansion.paths else []
    reports = []
    with cache_session(opts.cache):
        for path in expansion.paths:
            status, report = _prove_file(path, opts, many)
            if status is not None:
                statuses.append(status)
            if report:
                reports.append(report)
    if not statuses:  # every file was skipped: nothing was proved
        print("quadfix: no file defines both functions", file=sys.stderr)
        return EXIT_USAGE
    if opts.json and reports:
        import json

        print(json.dumps(reports if many else reports[0], indent=2))
    return next(code for code in EXIT_PRIORITY if code in statuses)
