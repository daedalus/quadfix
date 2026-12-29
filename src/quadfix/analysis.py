"""Static analysis, identification, growth measurement and rewriting."""

from __future__ import annotations

import argparse
import copy
import functools
import gc
import hashlib
import inspect
import itertools
import os
import random
import re
import sys
import time
from collections.abc import Callable, Iterator
from contextlib import nullcontext
from enum import StrEnum
from typing import Any

from .adapters import (
    AdaptedSpec,
    adapted_spec,
    argument_orders,
    match_conversion,
    spec_named,
    typed_spec,
    types_agree,
)
from .air import (
    PARAM_SCAN_CAVEAT,
    CallGraph,
    extract_air,
    fast_form_certificate,
    function_locals,
    identifiers_in,
    line_of,
    param_names,
    render,
    same_node,
    ts_function,
    ts_parse,
    ts_text,
    ts_walk,
)
from .cache import cache_result, cache_session, cached, function_hash
from .cegis import SKETCHES, cegis
from .common import (
    CALL_ERRORS,
    copy_args,
    counterexamples_for,
    is_unknown,
    load,
    record_counterexample,
    reraise_abort,
    run_safe,
    same_behaviour,
    short_hash,
)
from .config import ConfigError, config_defaults, find_pyproject, load_table
from .effects import outside_effect
from .fragments import WRAPPER_NAME, Fragment, discover_fragments
from .growth import bound_rank, degree, fit_slope, growth_label, hides_work, measure_growth
from .inputs import guess_model
from .library import LIBRARY_SOURCES, PREFERRED_IMPLS
from .mechanical import (
    ACCUMULATE,
    GROWING_MEMBERSHIP,
    GUARDED_PATTERNS,
    LIST_MEMBERSHIP,
    MEMBERSHIP_BUILTINS,
    PREFIX_SUMS,
    edits_overlap,
    mechanical_edits,
)
from .mechanisms import affinity
from .oracle import oracle_cases, target_oracle
from .paths import STDIN_ARG, expand_paths, is_python_name
from .proof import prove_equivalent, require_z3
from .sarif import RULE_HIDDEN, RULE_QUADRATIC, is_quadratic, to_sarif_many
from .similarity import spec_scores, tree_features
from .specs import (
    CONTAINER_STEP,
    SPECS,
    ArgShape,
    Counterexample,
    ItemOrder,
    Nodes,
    Spec,
    Widening,
    above_floors,
    above_margin_cases,
    argument_cases,
    below_floor_cases,
    broken_order_cases,
    constant_cases,
    container_cases,
    distinct_args,
    item_floors,
    item_margins,
    longest_case,
    other_width_cases,
    repeated_cases,
    row_widths,
    scalar_floors,
    scalar_orders,
    shapes,
    sorted_args,
    untried_constants,
    widened_cases,
    widened_shapes,
)
from .targets import (
    BudgetExceeded,
    TargetFunction,
    as_caller,
    discover_functions,
    held_tracer,
    load_target,
    memory_cap,
    parse_errors,
    required_arity,
    restore_stdio,
    sandboxed_calls,
    save_stdio,
    stdout_to_stderr,
    suppression_reason,
    trace_run,
    wall_clock,
)
from .views import (
    COLUMN_SUFFIX,
    callable_of,
    column_source,
    column_view,
    find_method,
    ignores_receiver,
    item_columns,
)

# ============================================================================
# 9. Standalone tool: analyze any Python program
# ============================================================================
#
#   quadfix analyze FILE            static analysis of every function (tree-sitter;
#                                  works on files with syntax errors too)
#   quadfix analyze FILE --run      also import the module and, for module-level
#                                  functions: identify known problems by behaviour,
#                                  measure cost growth, propose verified rewrites
#   quadfix analyze FILE --rewrite OUT   write a patched copy (implies --run)
#
# Importing runs the file's top-level code (under __name__ != "__main__"), so
# --run is opt-in. Every call into the target is line-budgeted to stop runaways.


def _routed_candidates(n_args: int | None, patterns) -> list:
    """Specs of this arity, the plausible ones first: affinity from the
    mechanism matrix. Only the order; ties and unmeasured specs keep registry
    order (stable sort), so worst case equals the plain scan."""
    candidates = [spec for spec in SPECS.values() if spec.arity == n_args]
    if patterns:
        candidates.sort(key=lambda spec: -affinity(spec.name, patterns))
    return candidates


def _probe_order(n_args: int | None, patterns, shape: dict[str, int] | None) -> Iterator:
    """_routed_candidates, then by tree similarity when `shape` (tree_features) is
    known. The table's first pick goes first: when it is right, the similarity
    index is never read."""
    routed = _routed_candidates(n_args, patterns)
    if not shape or not routed or n_args is None:
        yield from routed
        return

    first = routed[:1] if patterns else []
    yield from first
    scores = spec_scores(shape, n_args)
    # stable: specs of equal similarity keep the routed order
    yield from sorted(routed[len(first) :], key=lambda spec: -scores.get(spec.name, 0.0))


@held_tracer()  # outside: the cache key is the code right under it
@cache_result()
def identify(
    fn: Callable,
    budget: int,
    patterns: list[str] | None = None,
    shape: dict[str, int] | None = None,
) -> tuple[str | None, int, str]:
    """Which built-in specification does fn compute? Checked by running it on the
    spec's full bounded-exhaustive + random case set (line-budgeted). `patterns`
    (the function's static AIR tags) probes specs whose measured mechanism
    matches first, `shape` (its tree_features) those with a similar library impl;
    only the order changes. A function can match a spec and one that contains it
    (_wider_specs): the wider one is the answer, whichever is probed first.
    With --cache, the answer is kept by function hash: the same function and
    budget is not run again (the miss note quotes the probe order, so patterns
    are part of the key too). The note of a match is "" or RETYPED."""
    # quadfix false positive: reports O(n^2) for the nested loops, but they run over the fixed SPECS
    # registry, not over the analysed program's size.
    n_args = required_arity(fn)
    notes = []
    for spec in _probe_order(n_args, patterns, shape):
        checked, note = _probe(fn, spec, budget)
        if not checked:
            notes.append(note)
            continue

        widest, checked = _widest_match(fn, spec, checked, budget)
        return widest.name, checked, note
    return None, 0, "; ".join(notes[:2])


class Probed(StrEnum):
    """Which specs identify_adapted tries."""

    ALL = "all"
    TIMED = "timed"  # only those whose cost the static bound cannot see (`x in b`)


@held_tracer()  # outside: the cache key is the code right under it
@cache_result()
def identify_adapted(
    fn: Callable,
    budget: int,
    patterns: list[str] | None = None,
    shape: dict[str, int] | None = None,
    probed: Probed = Probed.ALL,
) -> tuple[str | None, int]:
    """(name, cases passed) of a specification fn computes with its parameters in
    another order or its result in another format, e.g.
    `two_sum[args 1,0; found]`; (None, 0) if none. For what identify() missed."""
    # quadfix false positive: reports O(n^2), but the loops run over the fixed SPECS
    # registry and the orders of at most three arguments.
    run = lambda args: trace_run(fn, args, budget)[0]
    n_args = required_arity(fn)
    bases = _probe_order(n_args, patterns, shape)
    if probed is Probed.TIMED:
        bases = (spec for spec in bases if spec.timed)
    for base in bases:
        for order in argument_orders(base.arity):
            conversion = match_conversion(run, base, order)
            if conversion is None:
                continue
            spec = adapted_spec(base, order, conversion)
            if not _slow_on(fn, spec, budget):
                continue
            widest, checked = _widest_match(fn, spec, sum(map(len, spec.cases())), budget)
            return widest.name, checked
    return None, 0


def _slow_on(fn: Callable, spec: Spec, budget: int) -> bool:
    """Is fn superlinear on spec's own worst inputs? An adapted match is only worth
    having there: "has a repeated character" is a longest repeated substring that
    is nonzero, but instant on that spec's long repetitive strings."""
    lines = measure_target(fn, spec.worst, RANK_SIZES, budget)
    if degree(growth_label(_steepest(lines))) > 1:
        return True
    return degree(growth_label(_steepest(time_growth(fn, spec.worst, RANK_TIME_SIZES)))) > 1


# identify() note: fn's results equal the spec's, but some have another type (1 for True)
RETYPED = "results of another type"
TYPE_NOTE = "original and rewrite return different types"


def _identify_target(fn: Callable, air, node, budget: int) -> tuple[str | None, int, str]:
    """identify(), then identify_adapted(): all specs only for a superlinear bound,
    a linear function is not worth the probes."""
    shape = tree_features(node)
    spec_name, checked, note = identify(fn, budget, air.tags, shape)
    if spec_name is None:
        probed = Probed.ALL if degree(air.bound) > 1 else Probed.TIMED
        spec_name, checked = identify_adapted(fn, budget, air.tags, shape, probed)
    elif note == RETYPED:
        typed = _typed_name(fn, spec_name, budget)
        note = RETYPED if typed == spec_name else ""
        spec_name = typed
    return spec_name, checked, note


@held_tracer()
def _typed_name(fn: Callable, spec_name: str, budget: int) -> str:
    """The matched spec, or its view with fn's result types: `duplicate[int]`."""
    return typed_spec(lambda args: trace_run(fn, args, budget)[0], spec_named(spec_name)).name


def _probe(fn: Callable, spec: Spec, budget: int) -> tuple[int, str]:
    """(cases passed, "" or RETYPED) if fn is right on every case of spec, else
    (0, why not)."""
    checked, typed = 0, ""
    for args, expected in spec.iter_cases():
        got, _ = trace_run(fn, args, budget)
        if is_unknown(got):
            over = Counterexample(args, expected, got, "exceeded the budget")
            return 0, f"{spec.name}: {over}"
        if not same_behaviour(got, ("ok", expected)):
            record_counterexample(spec.name, args, expected, "identify")
            return 0, f"not {spec.name}: {Counterexample(args, expected, got)}"
        if not typed and not types_agree(args, got[1], expected):
            typed = RETYPED
        checked += 1
    return checked, typed


def _widest_match(fn: Callable, spec: Spec, checked: int, budget: int) -> tuple[Spec, int]:
    """Climb from a matched spec to one that contains it, while fn matches that
    too: e.g. a suffix array matched as inverse_permutation is a suffix_array.
    One step is not enough: containment on finite cases is not transitive."""
    # quadfix false positive: reports O(n^2), but it climbs the fixed SPECS registry, one spec per
    # turn; the registry's chains are one step long.
    seen = [spec]  # two specs with the same oracle contain each other
    climbing = True
    while climbing:
        climbing = False
        for wider in _wider_specs(spec):
            if wider in seen:
                continue
            passed, _note = _probe(fn, wider, budget)
            if passed:
                spec, checked, climbing = wider, passed, True
                seen.append(wider)
                break
    return spec, checked


def _wider_specs(spec: Spec) -> Iterator[Spec]:
    """Specs whose oracle is right on every case of `spec`: e.g. suffix_array for
    inverse_permutation, since on a permutation the two agree."""
    # quadfix false positive: reports O(n^2), but it runs over the fixed SPECS registry; almost
    # every oracle fails on the first cases.
    if isinstance(spec, AdaptedSpec):
        wider = _wider_specs(spec.base)
        yield from (adapted_spec(w, spec.order, spec.conversion) for w in wider)
        return

    for other in SPECS.values():
        if other is not spec and other.arity == spec.arity and _contains(other, spec):
            yield other


def _contains(wide: Spec, narrow: Spec) -> bool:
    return all(
        same_behaviour(run_safe(wide.oracle, args), ("ok", expected))
        for args, expected in narrow.iter_cases()
    )


def guess_inputs(fn: Callable) -> Callable | None:
    """Default input model for growth measurement: a list of ints, plus k = n/4
    for a second argument. Used only if the function accepts it."""
    n_args = required_arity(fn)
    if n_args == 1:
        model = lambda n, rng: [(s,) for s in shapes(n, rng)]
    elif n_args == 2:
        model = lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)]
    else:
        return None
    ok = all(trace_run(fn, args, 100_000)[0][0] == "ok" for args in model(8, random.Random(0)))
    return model if ok else None


def measure_target(fn: Callable, model: Callable, sizes: list[int], budget: int) -> dict:
    # quadfix false positive: reports O(n*model) for the nested loops, but they run over the fixed
    # measurement sizes and the cases the input model returns for each size, not over the analysed
    # program's size; each run is line-budgeted.
    costs, used = [], []
    for n in sizes:
        worst, aborted = 0, False
        for args in model(n, random.Random(n)):
            got, count = trace_run(fn, args, budget)
            worst = max(worst, count)
            aborted |= is_unknown(got)
        if aborted:
            break
        costs.append(worst)
        used.append(n)
    if len(used) < 2 or len(set(used)) < 2:
        return dict(sizes=used, costs=costs, slope=None, label="over line budget")
    slope = fit_slope(used, costs)
    return dict(sizes=used, costs=costs, slope=round(slope, 2), label=growth_label(slope))


TIME_REPEATS = 5  # min-of-N per input: a single ~30 us call is mostly noise


def _fastest_call(fn: Callable, args: tuple, limit: float) -> float | None:
    """Fastest of TIME_REPEATS calls on fresh copies of args; None if one is stopped.
    Repeats end early once the calls so far took `limit`: long calls are not noisy.
    The cycle collector is off while a call runs, as in timeit: its pauses land
    at random and moved pascal_table's slope by 0.3 run to run. An outer line
    tracer (coverage on 3.11) is off too: it taxes Python lines, not C builtins."""
    best, spent = float("inf"), 0.0
    for _ in range(TIME_REPEATS):
        args_copy = copy_args(args)
        collecting = gc.isenabled()
        tracer = sys.gettrace()
        stdio = save_stdio()  # outside the timed window
        start = time.perf_counter()  # took stays defined if an alarm lands first
        try:
            # inside the try: an alarm handled as settrace returns (from 3.12 it
            # re-instruments loaded code) still gives back the tracer and gc
            gc.disable()
            sys.settrace(None)
            start = time.perf_counter()
            with wall_clock(), memory_cap():
                fn(*args_copy)
        except BudgetExceeded:
            return None
        except MemoryError:  # an allocation abort is no duration, like a timeout
            return None
        except CALL_ERRORS as exc:  # a raise or `sys.exit()` is timed like a return
            reraise_abort(exc)
        finally:
            took = time.perf_counter() - start
            try:
                restore_stdio(stdio)
            finally:
                # nested: an alarm after restore_stdio still gives back gc and the
                # tracer; the slow settrace goes last
                if collecting:
                    gc.enable()
                sys.settrace(tracer)
        best, spent = min(best, took), spent + took
        if spent > limit:
            break
    return best


def time_growth(fn: Callable, model: Callable, sizes: list[int], limit: float = 0.5) -> dict:
    """Wall-clock growth at larger sizes. Used when line counts may miss work
    done inside C builtins (slices, max over a slice, list.pop(0), `in` on lists).
    Stops once a single call takes longer than `limit` seconds."""
    return time_growths([fn], model, sizes, limit)[0]


def _timing(used: list[int], costs: list[float], over: bool) -> dict:
    """The time_growth result for the sizes measured before any stop."""
    if over:
        return dict(sizes=used, seconds=costs, slope=None, label="over time limit")
    if len(used) < 3 or len(set(used)) < 2 or min(costs) <= 0:
        return dict(sizes=used, seconds=costs, slope=None, label="too fast to time")
    slope = fit_slope(used, costs)
    return dict(
        sizes=used,
        seconds=[round(c, 5) for c in costs],
        slope=round(slope, 2),
        label=growth_label(slope),
    )


def time_growths(
    fns: list[Callable], model: Callable, sizes: list[int], limit: float = 0.5
) -> list[dict]:
    """time_growth for each of fns on the same inputs, interleaved call by call:
    load drift on the machine hits all of them alike, so their slopes compare.
    A function stops at its own limit; the others go on."""

    # quadfix false positive: reports O(n^3) for the nested loops, but they run over the
    # fixed timing sizes, the cases the input model returns for each size and the few
    # functions compared, not over the analysed program's size; each call runs under
    # wall_clock().
    used: list[list[int]] = [[] for _ in fns]
    costs: list[list[float]] = [[] for _ in fns]
    over = [False] * len(fns)
    live = list(range(len(fns)))
    for n in sizes:
        if not live:
            break
        worst = dict.fromkeys(live, 0.0)
        for args in model(n, random.Random(n)):
            for i in live:
                if over[i]:
                    continue
                took = _fastest_call(fns[i], args, limit)
                if took is None:
                    over[i] = True  # the stopped call has no duration: never a data point
                    continue
                worst[i] = max(worst[i], took)
        for i in live:
            if not over[i]:
                used[i].append(n)
                costs[i].append(worst[i])
        # a stopped function, or one past the limit at this size, is measured no further
        live = [i for i in live if not over[i] and worst[i] <= limit]
    return [_timing(used[i], costs[i], over[i]) for i in range(len(fns))]


_REPLACEMENTS: dict[str, tuple[str, str]] = {}
RANK_SIZES = [50, 100, 200]  # line counts for ranking library candidates
RANK_TIME_SIZES = [250, 500, 1000, 2000]  # wall clock: sees work inside C builtins


def replacement_for(spec_name: str) -> tuple[str, str] | None:
    """(source, origin) of a verified linear replacement: CEGIS first, otherwise
    the best non-decoy library implementation. Guarded specs keep the library
    form: their linear mechanisms assume exact int/bool arithmetic, and only the
    library's guarded impls (naive scan as fallback) preserve that.
    With --cache, the choice (CEGIS's answer included) is kept per spec, so a
    later run does not search the sketches again."""
    spec = spec_named(spec_name)
    if isinstance(spec, AdaptedSpec):
        src, origin = replacement_for(spec.base.name)
        return spec.wrap(src), f"{origin}, adapted"

    if spec_name not in _REPLACEMENTS:
        _REPLACEMENTS[spec_name] = cached(
            "replacement",
            lambda: _compute_replacement(spec_name),
            spec_name,
            _replacement_fingerprint(spec_name),
        )
    return _REPLACEMENTS[spec_name]


def _compute_replacement(spec_name: str) -> tuple[str, str]:
    result = cegis(SPECS[spec_name], SKETCHES)
    if result.solutions and not SPECS[spec_name].guarded:
        return result.solutions[0].src, "synthesized by CEGIS"
    # Rank by growth. Where the static bound exceeds the line counts,
    # work hides in C builtins (sum(a[i:j]) is one line, O(k)): time it.
    library = []
    for name, spec, decoy, src in LIBRARY_SOURCES:
        if spec != spec_name or decoy:
            continue
        fn = load(src, f"rank:{name}")
        bound = extract_air(src).bound
        slope = measure_growth(fn, SPECS[spec], RANK_SIZES).slope
        if SPECS[spec].timed or hides_work(bound, growth_label(slope)):
            timed = time_growth(fn, SPECS[spec].worst, RANK_TIME_SIZES)["slope"]
            slope = max(slope, timed or 0)
        library.append((slope, bound_rank(bound), name, src))
    _slope, _rank, name, src = _pick_ranked(library)
    return src.strip("\n") + "\n", f"library {name}"


def _replacement_fingerprint(spec_name: str) -> str:
    """What _compute_replacement reads for this spec: its flags and behaviour
    generators, its library implementations, and every sketch (CEGIS tries them
    all, pruning by arity only). Any change is a different answer, so a new key."""
    spec = SPECS[spec_name]
    parts = [repr((spec.timed, spec.guarded, spec.items))]
    parts += [function_hash(fn) for fn in (spec.oracle, spec.worst)]
    parts += [f"{name}:{decoy}:{src}" for name, s, decoy, src in LIBRARY_SOURCES if s == spec_name]
    parts += [
        f"{sketch.name}:{sketch.holes!r}:{function_hash(sketch.template)}" for sketch in SKETCHES
    ]
    return short_hash("\x1f".join(parts), 32)


def _pick_ranked(library: list[tuple]) -> tuple:
    """Lowest (slope, bound rank) entry, unless a `prefer = true` entry is within
    SLOPE_MARGIN of it: below the margin the measurement can't tell them apart."""
    if not library:  # no non-decoy library impl: nothing to rank
        raise ValueError("no library implementation to rank")
    best = min(library)
    tied = [e for e in library if e[2] in PREFERRED_IMPLS and e[0] < best[0] + SLOPE_MARGIN]
    return min(tied, default=best)


def _bound_names(fn_node) -> set[str]:
    """Names fn, or a function or lambda nested in it, binds; not its imports, which
    cannot be renamed."""
    # quadfix false positive: reports O(n^2), but each nested function's parameters
    # are read once: linear in the function.
    bound = set(function_locals(fn_node))
    for n in ts_walk(fn_node):
        if n.child_by_field_name("parameters") is not None:  # a def or a lambda
            bound.update(param_names(n))
        if n.type == "function_definition" and not same_node(n, fn_node):
            bound.add(ts_text(n.child_by_field_name("name")))
        if n.type == "as_pattern_target":  # `except E as e`, `with f() as g`
            bound |= identifiers_in(n)
    return bound


def _global_names(fn_node) -> set[str]:
    """Names fn reads that neither it nor a function nested in it binds."""
    return identifiers_in(fn_node) - _bound_names(fn_node)


def _fresh_locals(rep_fn, reserved: set[str]) -> dict[str, str]:
    """New names for the replacement's locals that are `reserved` in the target:
    `seen` -> `seen_2` when the target's parameter is `seen`."""
    # quadfix false positive: the count() loop stops at the first free suffix.
    clashes = (_bound_names(rep_fn) - set(param_names(rep_fn))) & reserved
    taken = identifiers_in(rep_fn) | _bound_names(rep_fn) | reserved
    fresh = {}
    for name in sorted(clashes):
        numbered = (f"{name}_{i}" for i in itertools.count(2))
        fresh[name] = next(new for new in numbered if new not in taken)
        taken.add(fresh[name])
    return fresh


def splice_function(src: str, fn_node, replacement_src: str, receivers: int = 0) -> str:
    """New text for fn_node: original header (signature, annotations, decorators
    outside the node) and docstring, with the replacement's body, its parameters
    renamed to the target's (past its `receivers`, an ignored self), its locals that
    clash with those renamed too, re-indented to the target's body column."""
    target_params = param_names(fn_node)
    rep_tree = ts_parse(replacement_src)
    rep_fn = ts_function(rep_tree)
    rep_params = param_names(rep_fn)
    used_globals = _global_names(rep_fn)
    if set(target_params) & used_globals:
        raise ValueError(
            f"parameter names {set(target_params) & used_globals} would "
            f"shadow names the replacement uses"
        )
    rename = dict(zip(rep_params, target_params[receivers:]))
    reserved = set(target_params)
    own = ts_text(rep_fn.child_by_field_name("name"))
    if own in used_globals and top_level_start(fn_node) != _statement_start(fn_node):
        raise ValueError("a recursive replacement cannot call itself by a method's name")
    if own in used_globals:
        # a recursive replacement calls itself by the target's name from now on
        target = ts_text(fn_node.child_by_field_name("name"))
        if target in target_params:
            raise ValueError(f"a parameter would shadow the self-call {target}")
        rename[own] = target
        reserved.add(target)
    rename |= _fresh_locals(rep_fn, reserved)
    rendered = render(replacement_src.encode(), rep_tree.root_node, rename, lambda _n: False)
    rep_body = ts_function(ts_parse(rendered)).child_by_field_name("body")
    body_text = rendered.encode()[rep_body.start_byte : rep_body.end_byte].decode()
    rep_col = rep_body.start_point[1]

    data = src.encode()
    body = fn_node.child_by_field_name("body")
    col = body.start_point[1]
    stmts = body.named_children
    keep_until = body.start_byte
    if (
        stmts
        and stmts[0].type == "expression_statement"
        and stmts[0].named_children
        and stmts[0].named_children[0].type == "string"
    ):
        keep_until = stmts[1].start_byte if len(stmts) > 1 else None
    head = (
        data[fn_node.start_byte : keep_until].decode()
        if keep_until is not None
        else data[fn_node.start_byte : stmts[0].end_byte].decode() + "\n" + " " * col
    )
    lines = body_text.split("\n")
    lines = [lines[0]] + [(" " * col + l[rep_col:]) if l.strip() else "" for l in lines[1:]]
    return head + "\n".join(lines)


def _import_offset(tree) -> int:
    """Byte offset after the module's leading docstring, __future__ imports and
    comments: where new import lines go (0 when the module starts with code)."""
    insert_at = 0
    for child in tree.root_node.named_children:
        is_doc = (
            child.type == "expression_statement"
            and child.named_children
            and child.named_children[0].type == "string"
        )
        if not (is_doc or child.type in ("future_import_statement", "comment")):
            break
        insert_at = child.end_byte
    return insert_at


def ensure_imports(src: str, needed: dict[str, str]) -> str:
    """Insert import lines for names the replacements use, after any module
    docstring and __future__ imports, unless the module already binds them."""
    tree = ts_parse(src, strict=False)
    # module-level imports only: a function-local `import heapq` does not bind
    # heapq for a module-level rewrite
    # quadfix false positive: reports O(n^2) for imports x walk, but each import
    # statement is walked once, so the work is linear in the import block.
    imports = [
        child
        for child in tree.root_node.named_children
        if child.type in ("import_statement", "import_from_statement")
    ]
    bound = {
        ts_text(node)
        for stmt in imports
        for node in ts_walk(stmt)
        if node.type in ("dotted_name", "identifier")
        and node.parent is not None
        and node.parent.type in ("import_statement", "import_from_statement", "aliased_import")
    }
    missing = [line for name, line in needed.items() if name not in bound]
    if not missing:
        return src
    insert_at = _import_offset(tree)
    block = "\n".join(missing)
    if insert_at == 0:
        return block + "\n" + src
    data = src.encode()
    return data[:insert_at].decode() + "\n" + block + data[insert_at:].decode()


FRAGMENT_MARK = "@"  # edit key `func@line`: a call site that replaces a fragment
HELPER_PREFIX = "_quadfix_"  # module-level function a call site delegates to
# small inputs for verifying a fragment rewrite; Fibonacci-ish so each size
# crosses the previous ones (a fragment's cost often jumps at a power-of-two
# boundary or a recurrence step)
FRAGMENT_CHECK_SIZES = [1, 2, 3, 5, 8, 13, 21, 34, 55]
SLOPE_MARGIN = 0.3  # a replacement must beat the original by this much
NO_SLOPE = 9.0  # an unmeasurable slope ranks as infinitely slow, never as fast
NO_REASON = "no reason given"  # a false-positive tag with no text after it
CALL_RE = re.compile(r"(\w+)\s*\(")
SUPPRESSED_BOUND = "suppressed"  # bound of a `# quadfix false positive:` function: never analyzed


def fragment_function(frag: Fragment, params: tuple[str, ...], namespace: dict, tag: str):
    """The fragment as a function over `params`, compiled in the target's globals."""
    scope = dict(namespace)
    exec(compile(frag.wrapper(params), f"<acl:fragment:{tag}>", "exec"), scope)  # noqa: S102
    return scope[WRAPPER_NAME]


def match_fragments(src: str, t, namespace: dict, path: str, budget: int) -> list[dict]:
    """Largest non-overlapping fragments of t that compute a known spec.
    Each is (fragment, params, spec_name, checked, function)."""
    # quadfix false positive: reports O(n*src) for the nested loops, but discover_fragments yields
    # at most MAX_FRAGMENTS fragments of at most MAX_INPUTS inputs, which bounds the permutations
    # and the overlap check over `chosen`; each identify run is line-budgeted.
    matches = []
    for frag in discover_fragments(src, t.node):
        for params in itertools.permutations(frag.inputs):
            try:
                fn = fragment_function(frag, params, namespace, f"{path}:{frag.line}")
            except SyntaxError:
                continue
            spec_name, checked, note = identify(fn, budget)
            if spec_name:
                if note == RETYPED:
                    spec_name = _typed_name(fn, spec_name, budget)
                matches.append(
                    dict(frag=frag, params=params, spec=spec_name, checked=checked, fn=fn)
                )
                break
    matches.sort(key=lambda m: m["frag"].start - m["frag"].end)
    chosen: list[dict] = []
    for m in matches:
        f = m["frag"]
        if all(f.end <= c["frag"].start or f.start >= c["frag"].end for c in chosen):
            chosen.append(m)
    return sorted(chosen, key=lambda m: m["frag"].start)


def needs_timing(spec_name: str | None, bound: str, label: str) -> bool:
    """Is work hidden in C builtins? Always for a spec marked `timed`; otherwise
    when the static bound exceeds the measured line counts."""
    return (spec_name is not None and spec_named(spec_name).timed) or hides_work(bound, label)


def fragment_speedup(fn: Callable, rep_fn: Callable, spec_name: str, src: str, opts) -> bool:
    """Is rep_fn measurably faster than the fragment wrapper fn? Lines first,
    then wall clock where the static bound shows work inside C builtins."""
    worst = spec_named(spec_name).worst
    slope = measure_target(fn, worst, opts.sizes, opts.budget)["slope"]
    rep_slope = measure_target(rep_fn, worst, opts.sizes, opts.budget)["slope"]
    rep_slope = NO_SLOPE if rep_slope is None else rep_slope
    faster = slope is None or rep_slope < slope - SLOPE_MARGIN
    bound = extract_air(src).bound
    if slope is not None and (
        spec_named(spec_name).timed or hides_work(bound, growth_label(slope))
    ):
        # interleaved: load drift on the machine hits both alike
        timed, rep_timed = (t["slope"] for t in time_growths([fn, rep_fn], worst, opts.time_sizes))
        faster |= timed is not None and rep_timed is not None and rep_timed < timed - SLOPE_MARGIN
    return faster


def helper_source(rep_src: str, name: str) -> str:
    """The replacement function, renamed to `name`, its self-calls included."""
    tree = ts_parse(rep_src)
    own = ts_text(ts_function(tree).child_by_field_name("name"))
    return render(rep_src.encode(), tree.root_node, {own: name}, lambda _n: False)


def _statement_start(fn_node) -> int:
    """Start of the def, its decorators included."""
    parent = fn_node.parent
    decorated = parent is not None and parent.type == "decorated_definition"
    return (parent if decorated else fn_node).start_byte


def top_level_start(node) -> int:
    """Start of the module-level statement that holds node."""
    while node.parent is not None and node.parent.parent is not None:
        node = node.parent
    return node.start_byte


def _guarded_fragment(m, rep_src, origin, name: str, opts) -> tuple[str, str] | None:
    """(source, origin) of a helper that runs match m's own statements on what the
    replacement was not verified for; None when it answers alike on every type tried.
    ValueError where a whole function would be refused too."""
    spec_name = m["spec"]
    src = m["frag"].wrapper(m["params"]).replace(WRAPPER_NAME, name, 1)
    t = discover_functions(ts_parse(src))[0]
    _refuse_outside_effect(src, t.node, m["fn"])
    t.qualname = f"{name.removeprefix(HELPER_PREFIX)}_fast"
    edits: list = []
    rep_fn = load(rep_src, f"replacement:{spec_name}")
    t.constants = list(_own_constants(m["fn"]))[:MAX_CONSTANTS]
    queue_whole_edit(src, t, m["fn"], rep_fn, spec_name, rep_src, origin, opts, edits, {})
    return (_spliced(src, edits), edits[0][5]) if len(edits) > 1 else None


def queue_fragment_edits(src, t, m, rep_src, origin, fn, model, state) -> str:
    """Add the call-site edit (and, once per spec, the helper) for match m.
    state = (edits, originals, models, helpers, opts). Returns the report status."""
    edits, originals, models, helpers, opts = state
    frag, spec_name = m["frag"], m["spec"]
    name = HELPER_PREFIX + re.sub(r"\W+", "_", spec_name).strip("_")  # duplicate[int]
    if model is None:
        return "refused: no input model to verify the enclosing function"
    if sorted_args(spec_named(spec_name)):
        return "refused: the replacement needs a sorted list, which a fragment does not check"
    own = f"{name}_{frag.line}"
    try:
        guarded = _guarded_fragment(m, rep_src, origin, own, opts)
    except ValueError as exc:
        return f"refused: {exc}"
    if guarded:
        # the helper holds this fragment's statements: no other fragment can share it
        name, (text, origin) = own, guarded
        pos = top_level_start(t.node)
        edits.append((pos, pos, text + "\n\n", name, spec_name, origin, rep_src))
        originals[name] = m["fn"]
    elif spec_name not in helpers:
        helpers[spec_name] = name
        pos = top_level_start(t.node)
        text = helper_source(rep_src, name) + "\n\n"
        edits.append((pos, pos, text, name, spec_name, origin, rep_src))
    call = f"{frag.output} = {name}({', '.join(m['params'])})"
    key = f"{t.qualname}{FRAGMENT_MARK}{frag.line}"
    edits.append((frag.start, frag.end, call, key, spec_name, origin, ""))
    originals[key] = fn
    models[key] = model
    return "queued"


def analyze_fragments(src, t, fn, path, opts, model, state) -> list[dict]:
    """Report (and with --rewrite queue) partial matches inside an unidentified function."""
    namespace = fn.__globals__
    found = []
    for m in match_fragments(src, t, namespace, path, opts.budget // 10):
        frag, spec_name = m["frag"], m["spec"]
        rep_src, origin = replacement_for(spec_name)
        rep_fn = load(rep_src, f"replacement:{spec_name}")
        entry = dict(
            line=frag.line,
            end_line=frag.end_line,
            spec=spec_name,
            inputs=list(m["params"]),
            output=frag.output,
            identification=f"matches the `{spec_name}` oracle on {m['checked']} inputs",
            origin=origin,
            rewrite=None,
        )
        found.append(entry)
        if not opts.rewrite:
            continue
        if not fragment_speedup(m["fn"], rep_fn, spec_name, frag.wrapper(m["params"]), opts):
            entry["rewrite"] = "skipped: replacement is not measurably faster"
            continue
        entry["rewrite"] = queue_fragment_edits(
            src, t, m, rep_src, origin, fn, model, (*state, opts)
        )
    return found


def fragment_difference(old_fn: Callable, new_fn: Callable, model: Callable, budget: int):
    """(first differing input or None, inputs compared) for two enclosing functions.
    A run over budget on either side is inconclusive and returned like a difference."""
    # quadfix false positive: reports O(n^2*model) for the nested loops, but they run over the fixed
    # FRAGMENT_CHECK_SIZES and the cases the input model returns for each size, not over the
    # analysed program's size; each run is line-budgeted.
    checked = 0
    returned = False  # some input returned normally on the original, not raised
    last = ((), ("raise", ""), None)  # the last compared case, for the report
    for n in FRAGMENT_CHECK_SIZES:
        for args in model(n, random.Random(n)):
            old, _ = trace_run(old_fn, args, budget)
            new, _ = trace_run(new_fn, args, budget)
            if is_unknown(old) or is_unknown(new):
                # an unfinished run proves nothing either way: withhold, never "equal"
                over = [
                    n for n, b in (("the original", old), ("the rewrite", new)) if is_unknown(b)
                ]
                note = " and ".join(over) + " exceeded the budget"
                return Counterexample(args, old[1], new, note), checked
            if not same_behaviour(new, old):
                return Counterexample(args, old[1], new), checked
            if not types_agree(args, new[1], old[1]):
                return Counterexample(args, old[1], new), checked
            checked += 1
            returned = returned or old[0] == "ok"
            last = (args, old, new)

    # every input raised on both sides (a missing keyword argument, say), or
    # there was none: the rewritten code never ran to a result, so nothing was verified
    if not returned:
        args, old, new = last
        return Counterexample(args, old[1], new, "no input returned normally"), checked
    return None, checked


def verify_fragment_edit(key, spec_name, origin, namespace, originals, models, opts) -> dict:
    """Result row for a call-site edit: the rewritten enclosing function must
    behave like the original on the input model."""
    new_fn = namespace[key.split(FRAGMENT_MARK)[0]]
    cex, checked = fragment_difference(originals[key], new_fn, models[key], opts.budget)
    return dict(
        function=key,
        spec=spec_name,
        origin=origin,
        verified=cex is None,
        checked=checked,
        counterexample=str(cex) if cex else None,
        growth=measure_target(new_fn, models[key], opts.sizes, opts.budget),
        proof=None,
        applied=True,
    )


def surviving_edits(edits: list, failed: set[str]) -> list:
    """Edits left once failed ones go: a failed spec takes all its fragment
    edits with it, and a helper with no call site left goes too."""
    is_fragment = lambda e: FRAGMENT_MARK in e[3] or e[3].startswith(HELPER_PREFIX)  # noqa: E731
    bad_specs = {e[4] for e in edits if e[3] in failed and is_fragment(e)}
    kept = [e for e in edits if e[3] not in failed and not (is_fragment(e) and e[4] in bad_specs)]
    called = {e[4] for e in kept if FRAGMENT_MARK in e[3]}
    return [e for e in kept if not e[3].startswith(HELPER_PREFIX) or e[4] in called]


NO_MODEL = "refused: no input model to verify the enclosing function"
MECHANICAL_ORIGINS = {
    "counting_while": "mechanical: counting while -> for range",
    "queue_list": "mechanical: list-as-queue -> collections.deque",
    LIST_MEMBERSHIP: "mechanical: membership tests on a list -> on a set, int-guarded",
    PREFIX_SUMS: "mechanical: sums of slices -> prefix sums, int-guarded",
    GROWING_MEMBERSHIP: "mechanical: growing seen-list membership -> on a set, int-guarded",
}


def _queue_mechanical(t, fn, group, model, state) -> dict:
    """Queue one mechanical pattern's byte edits as a single edit group (a
    partial application would be broken) and return its report row."""
    edits, originals, models, _helpers = state
    pattern = group[0].pattern
    key = f"{t.qualname}{FRAGMENT_MARK}mechanical:{pattern}"
    for e in group:
        edits.append((e.start, e.end, e.text, key, key, MECHANICAL_ORIGINS[pattern], e.rep_src))
    originals[key] = fn
    models[key] = model
    return dict(
        pattern=pattern,
        lines=sorted({e.line for e in group}),
        note=group[0].note,
        rewrite="queued",
    )


def _mechanical_groups(found) -> dict[str, list]:
    """The found edits grouped by pattern, in one pass over them."""
    groups: dict[str, list] = {}
    for e in found:
        groups.setdefault(e.pattern, []).append(e)
    return groups


def _refused_mechanical(pattern, group, reason: str = NO_MODEL) -> dict:
    """The row for one pattern that is not queued, by default because there is
    nothing to verify the rewrite against."""
    return dict(
        pattern=pattern,
        lines=sorted({e.line for e in group}),
        note=group[0].note,
        rewrite=reason,
    )


def _edited_function(t, fn, group) -> Callable:
    """The function with a group's edits applied, compiled in the target's globals."""
    # quadfix false positive: reports O(n^2) for the slices in the loop, but they are disjoint
    # pieces of data: together one copy of it.
    data, base = t.node.text, t.node.start_byte
    pieces, pos = [], 0  # one join instead of a copy per edit
    for e in sorted(group, key=lambda e: e.start):
        pieces += [data[pos : e.start - base], e.text.encode()]
        pos = e.end - base
    data = b"".join([*pieces, data[pos:]])
    scope = dict(fn.__globals__)
    for rep_src in {e.rep_src for e in group}:
        exec(rep_src, scope)  # noqa: S102 - the import the edits need
    exec(compile(data, f"<acl:mechanical:{t.qualname}>", "exec"), scope)  # noqa: S102
    return scope[ts_text(t.node.child_by_field_name("name"))]


def _guarded_refusal(t, fn, group, opts, model, queued: list) -> str | None:
    """Why a group of GUARDED_PATTERNS is not queued, or None. Unlike the other
    mechanical patterns they add work (a set, sums), so they have to pay for it."""
    shadowed = sorted(MEMBERSHIP_BUILTINS & fn.__globals__.keys())
    if shadowed:
        return f"refused: the module redefines a builtin ({', '.join(shadowed)})"
    needs_import = any(e.rep_src for e in group)
    if (
        needs_import
        and fn.__globals__.get(ACCUMULATE, itertools.accumulate) is not itertools.accumulate
    ):
        return f"refused: the module redefines {ACCUMULATE}"
    if edits_overlap(group, [(e[0], e[1]) for e in queued]):
        return "refused: overlaps another rewrite"

    # both sides compiled from source: a decorator would time on one side only
    pair = [_edited_function(t, fn, []), _edited_function(t, fn, group)]
    old, new = (timing["slope"] for timing in time_growths(pair, model, opts.time_sizes))
    if old is None or new is None or new >= old - SLOPE_MARGIN:
        return "skipped: not measurably faster"
    return None


def analyze_mechanical(t, fn, opts, model, state) -> list[dict]:
    """Mechanical pattern rewrites for an unidentified function: counting
    whiles -> for-range, list-as-queue -> deque, list membership -> set, slice sums -> prefix sums. Each pattern's edits are
    queued as one group (a partial application would be broken), and
    write_rewrite verifies the rewritten function against the original on the
    input model; a failed group is withheld whole."""
    # quadfix false positive: reports O(n^2) for patterns x edits, but each edit is in one group.
    if not opts.rewrite:
        return []  # the static hints already report the patterns themselves
    groups = _mechanical_groups(mechanical_edits(t.node))
    if not groups:
        return []
    if model is None:
        return [_refused_mechanical(p, g) for p, g in sorted(groups.items())]
    rows = []
    for pattern, group in sorted(groups.items()):
        reason = None
        if pattern in GUARDED_PATTERNS:
            reason = _guarded_refusal(t, fn, group, opts, model, state[0])
        if reason is None:
            rows.append(_queue_mechanical(t, fn, group, model, state))
        else:
            rows.append(_refused_mechanical(pattern, group, reason))
    return rows


def _improve_kept_body(t, fn, spec_name: str, opts, state: tuple) -> list[dict]:
    """analyze_mechanical for the original body a guarded rewrite keeps: it still runs on
    the items the guard turns away. Verified without the guard, which would answer the
    ordinary inputs in its place."""
    # quadfix false positive: reports O(n^2) for patterns x edits, but each edit is in one
    # group, and a function matches at most the few mechanical patterns.
    guarded = any(e[3] == t.qualname and e[0] == e[1] for e in state[0])
    if not guarded or not t.module_level or t.columns or t.receivers:
        return []
    spec = spec_named(spec_name)
    rows = []
    for pattern, group in sorted(_mechanical_groups(mechanical_edits(t.node)).items()):
        if pattern == PREFIX_SUMS:
            continue  # for int lists alone, which the guard above answers
        reason = None
        if pattern in GUARDED_PATTERNS:
            reason = _guarded_refusal(t, fn, group, opts, spec.worst, [])
        if reason is None:
            reason = _kept_body_difference(fn, _edited_function(t, fn, group), spec, opts.budget)
        if reason is None:
            rows.append(_queue_mechanical(t, fn, group, spec.worst, (*state, {})))
        else:
            rows.append(_refused_mechanical(pattern, group, reason))
    return rows


def _kept_body_difference(fn: Callable, edited: Callable, spec, budget: int) -> str | None:
    """Where the kept body with its edits differs from the original, on the spec's cases,
    other item types, containers and in the arguments afterwards."""
    ex, rd = spec.cases()
    if cases_differ(fn, edited, [args for args, _ in ex + rd], budget):
        return "refused: differs on the specification's cases"
    cex, _kind, _checked = widened_difference(fn, edited, spec, budget)
    others = container_differences(fn, edited, spec, budget)
    if cex is not None or others or argument_differences(fn, edited, spec, budget):
        return "refused: differs on other items, containers or in its arguments"
    return None


def _steepest(*measures: dict | None) -> float:
    """The largest slope among growth and timing results. One stopped at its limit
    ranks as infinitely slow; one too fast to time says nothing."""
    slopes = [0.0]
    for m in measures:
        if m is None:
            continue
        if m["label"].startswith("over "):
            slopes.append(NO_SLOPE)
        elif m["slope"] is not None:
            slopes.append(m["slope"])
    return max(slopes)


def _candidate_growth(fn: Callable, src: str, model: Callable, timed: bool, opts) -> dict:
    """bound, growth and (where line counts may miss work, or the target was
    timed) timing of one synthesized candidate."""
    bound = extract_air(src).bound
    found: dict[str, Any] = dict(
        bound=bound, growth=measure_target(fn, model, opts.sizes, opts.budget)
    )
    if timed or needs_timing(None, bound, found["growth"]["label"]):
        found["timing"] = time_growth(fn, model, opts.time_sizes)
    return found


@held_tracer()
def synthesize_target(
    name: str,
    fn: Callable,
    user_model: Callable | None,
    model: Callable | None,
    dyn: dict,
    opts,
) -> dict:
    """{"synthesis": ...}: a measurably faster sketch filling that agrees with fn
    itself, for a superlinear fn that no spec matched; else {}. Report only: the
    inputs are a guess at fn's domain, so nothing is queued for --rewrite."""
    # quadfix false positive: reports O(n^2), but it measures the few fillings CEGIS
    # accepted, at the fixed measurement sizes.
    if dyn["identified_as"] or model is None:
        return {}
    slope = _steepest(dyn["growth"], dyn.get("timing"))
    if degree(growth_label(slope)) < 2:
        return {}

    cases = oracle_cases(fn, user_model)
    spec = target_oracle(fn, name, cases, opts.budget // 10, opts.budget)
    if cases is None or spec is None:
        return {}

    for solution in cegis(spec, SKETCHES).solutions:
        measured = _candidate_growth(solution.fn, solution.src, model, "timing" in dyn, opts)
        if _steepest(measured["growth"], measured.get("timing")) >= slope - SLOPE_MARGIN:
            continue
        found = dict(
            sketch=solution.sketch,
            source=_with_imports(solution.src, [solution.src]),
            checked=solution.checked,
            raised=spec.raised,
            domain=cases.domain,
            **measured,
        )
        return {"synthesis": found}
    return {}


def _runnable(t: TargetFunction, namespace: dict, path: str) -> tuple[Callable | None, str]:
    """(the target as a plain function, "") or (None, why it is not run). A method
    that never reads self or cls runs without it."""
    if t.module_level:
        fn = namespace.get(t.qualname)
        if not inspect.isfunction(fn) or fn.__code__.co_filename != path:
            return None, "not a plain function at runtime"
        return fn, ""

    fn, t.receivers = find_method(namespace, t.qualname)
    if not t.in_class or fn is None or fn.__code__.co_filename != path:
        return None, "only module-level functions and plain methods are executed"
    if t.receivers and not ignores_receiver(t.node):
        return None, "a method that reads its receiver is not executed"
    # a second def of the same name replaced this one
    if fn.__code__.co_firstlineno not in (line_of(t.node), line_of(t.node.parent)):
        return None, "not a plain function at runtime"
    return callable_of(namespace, t.qualname), ""


def analyze_program(path: str, src: str, opts) -> dict:
    """The report on one program; under --run its functions are called sandboxed."""
    with sandboxed_calls() if opts.run else nullcontext():
        return _analyze_program(path, src, opts)


def _analyze_program(path: str, src: str, opts) -> dict:
    # quadfix false positive: reports O(n^2) for the nested loops, but the only inner loop is the
    # sum over one target's air.loops, so over all targets it visits each loop once. The line-
    # budgeted runs it triggers are separate costs.
    tree = ts_parse(src, strict=False)
    report: dict[str, Any] = dict(
        file=path, parse_errors=parse_errors(tree), functions=[], rewrites=[], import_error=None
    )
    targets = discover_functions(tree)
    # a suppressed function's bound is not real, so its callers do not count it either
    graph = CallGraph(tree.root_node, skipped=lambda fn: suppression_reason(fn) is not None)
    module_key = hashlib.sha256(src.encode("utf-8", "surrogatepass")).hexdigest()
    if opts.function:
        wanted = set(opts.function)
        targets = [
            t for t in targets if t.qualname in wanted or t.qualname.split(".")[-1] in wanted
        ]
    namespace = None
    if opts.run:
        try:
            namespace = load_target(path, src, opts.budget)
        except KeyboardInterrupt:
            raise  # Ctrl+C stops quadfix, it is not the program's import error
        except BaseException as exc:  # noqa: BLE001 - report, don't crash
            report["import_error"] = f"{type(exc).__name__}: {exc}"
    user_model = eval(opts.input_gen, {"random": random}) if opts.input_gen else None  # noqa: S307
    edits = []
    originals: dict[str, Callable] = {}
    models: dict[str, Callable] = {}
    helpers: dict[str, str] = {}
    columns: dict[str, dict[int, str]] = {}
    prove_n = getattr(opts, "prove", None)
    prove_timeout = getattr(opts, "prove_timeout", 60.0)
    for t in targets:
        suppression = suppression_reason(t.node)
        if suppression is not None:
            # `# quadfix false positive:`: skip all later --run processing entirely;
            # only the static finding stands (bound, hidden costs, hints are set to
            # minimal values below). The annotation claims the finding is not real,
            # so executing the function would only spend the line budget.
            entry: dict[str, Any] = dict(
                name=t.qualname,
                line=line_of(t.node),
                params=[],
                loops=0,
                amortized_loops=0,
                nested_loop_bound=SUPPRESSED_BOUND,
                estimated_bound=SUPPRESSED_BOUND,
                inherited_from=None,
                suppression=suppression,
                amortization=[],
                hidden_costs=[],
                hints=[],
                caveats=[],
                dynamic=None,
            )
            report["functions"].append(entry)
            continue
        # keyed by the node's own text, its start line and name: the AIR stores
        # absolute line numbers, so the same function elsewhere is a new entry. One that
        # calls a function of the module depends on the rest of the file too
        air = cached(
            "air",
            functools.partial(graph.air, t.node, t.qualname),
            ts_text(t.node),
            t.node.start_point[0],
            t.qualname,
            module_key if graph.names & set(CALL_RE.findall(ts_text(t.node))) else "",
        )
        entry = dict(
            name=t.qualname,
            line=air.line,
            params=air.params,
            loops=len(air.loops),
            amortized_loops=sum(l["amortized"] for l in air.loops),
            nested_loop_bound=air.naive_bound,
            estimated_bound=air.bound,
            inherited_from=air.inherited,
            suppression=suppression,
            amortization=air.evidence,
            hidden_costs=air.hidden,
            hints=air.hints,
            caveats=air.uncertainties,
            dynamic=None,
        )
        report["functions"].append(entry)
        if namespace is None or t.qualname == "<module>":
            continue
        dyn: dict = {}
        entry["dynamic"] = dyn
        fn, refused = _runnable(t, namespace, path)
        if fn is None:
            dyn["skipped"] = refused
            continue
        if (
            inspect.iscoroutinefunction(fn)
            or inspect.isasyncgenfunction(fn)
            or inspect.isgeneratorfunction(fn)
        ):
            dyn["skipped"] = "async functions and generators are not executed"
            continue
        if fast_form_certificate(air):
            # no reference implementation in the library carries this
            # certificate. It skips dynamic work only; hidden costs and
            # hints still report above, because it never suppresses a
            # static finding by itself.
            dyn["skipped"] = (
                "amortized container state, no hidden-cost pattern: the "
                "fast-form certificate (never a slow implementation in the "
                "library corpus)"
            )
            continue
        # items[i].price: from here on fn takes the prices. --input-gen makes the
        # program's own rows, so what runs on it stays the function itself
        t.columns = item_columns(t.node, t.receivers)
        direct, fn = fn, column_view(fn, t.columns)
        if t.columns:
            dyn["columns"] = {caller_params(t)[i]: name for i, name in t.columns.items()}
            columns[t.qualname] = t.columns
        measured = fn if user_model is None else direct
        spec_name, checked, note = _identify_target(fn, air, t.node, opts.budget // 10)
        dyn["identified_as"] = spec_name
        dyn["identification"] = (
            f"matches the `{spec_name}` oracle on {checked} inputs"
            if spec_name
            else note or "no built-in spec with this arity"
        )
        if not spec_name and t.module_level:
            frag_model = user_model or guess_inputs(direct)
            state = (edits, originals, models, helpers)
            found = analyze_fragments(src, t, direct, path, opts, frag_model, state)
            if found:
                dyn["fragments"] = found
            mech = analyze_mechanical(t, direct, opts, frag_model, state)
            if mech:
                dyn["mechanical"] = mech
        model = spec_named(spec_name).worst if spec_name else user_model or guess_inputs(fn)
        if user_model is not None:
            model = user_model
        if model is None and (guess := guess_model(fn)) is not None:
            # measured on only: frag_model above, which verifies edits, stays None
            dyn["input_model"], model = guess
        # with a replacement on the same worst-case model, both are timed
        # interleaved below: load drift on the machine then hits both alike
        paired = bool(spec_name) and user_model is None
        timed = False
        if model is None:
            dyn["growth"] = "no input model; pass --input-gen 'lambda n, rng: [(args,), ...]'"
        else:
            dyn["growth"] = measure_target(measured, model, opts.sizes, opts.budget)
            g = dyn["growth"]
            exceeds = needs_timing(spec_name, air.bound, g["label"])
            unsure = any(PARAM_SCAN_CAVEAT in u for u in air.uncertainties)
            if g["slope"] is not None and (exceeds or unsure):
                reason = (
                    "static estimate exceeds the line counts"
                    if exceeds
                    else "a search of a parameter may be a pass over a list"
                )
                dyn["note"] = (
                    f"{reason}: work inside "
                    "C builtins is invisible to line counting, so timing "
                    "at larger sizes too"
                )
                timed = True
                if not paired:
                    dyn["timing"] = time_growth(measured, model, opts.time_sizes)
        dyn.update(synthesize_target(t.qualname, measured, user_model, model, dyn, opts))
        if spec_name:
            rep_src, origin = replacement_for(spec_name)
            rep_fn = load(rep_src, f"replacement:{spec_name}")
            rep_growth = measure_target(
                rep_fn, spec_named(spec_name).worst, opts.sizes, opts.budget
            )
            dyn["replacement"] = dict(
                origin=origin, bound=extract_air(rep_src).bound, growth=rep_growth
            )
            target_slope = dyn["growth"].get("slope") if isinstance(dyn["growth"], dict) else None
            # slope 0.0 (an O(1) replacement) is a slope, not a missing one
            rep_slope = rep_growth["slope"] if rep_growth["slope"] is not None else NO_SLOPE
            faster = target_slope is None or rep_slope < target_slope - SLOPE_MARGIN
            if timed:
                worst = spec_named(spec_name).worst
                if paired:
                    dyn["timing"], rep_time = time_growths([fn, rep_fn], worst, opts.time_sizes)
                else:
                    rep_time = time_growth(rep_fn, worst, opts.time_sizes)
                dyn["replacement"]["timing"] = rep_time
                faster |= _timed_faster(dyn["timing"], rep_time)
            if _is_rewritten(t):
                # line counts put the bare helper ahead of the guard in front of it
                faster = False
                dyn["rewrite_skipped"] = "already rewritten by quadfix"
            elif not faster:
                dyn["rewrite_skipped"] = "replacement is not measurably faster"
            if prove_n is not None and not opts.rewrite:
                dyn["proof"] = _prove(fn, rep_fn, spec_name, prove_n, prove_timeout).as_dict()
            if opts.rewrite and faster:
                try:
                    if note == RETYPED:
                        _refuse_mixed_types(fn, rep_fn, spec_named(spec_name), opts.budget)
                    _refuse_outside_effect(src, t.node, direct)
                    t.constants = list(_own_constants(direct))[:MAX_CONSTANTS]
                    queue_whole_edit(
                        src, t, fn, rep_fn, spec_name, rep_src, origin, opts, edits, dyn
                    )
                    originals[t.qualname] = fn
                    kept = _improve_kept_body(t, fn, spec_name, opts, (edits, originals, models))
                    if kept:
                        dyn["mechanical"] = kept
                except ValueError as exc:
                    dyn["rewrite_refused"] = str(exc)
    if opts.rewrite:
        report["rewrites"] = write_rewrite(path, src, edits, opts, originals, models, columns)
    return report


def _rewritten_source(src: str, edits: list) -> str:
    return _with_imports(_spliced(src, edits), [rep_src for *_, rep_src in edits])


def _spliced(src: str, edits: list) -> str:
    """src with the edits' texts in place."""
    data = src.encode()
    # by end too: a guard inserted where a replaced statement starts goes in after it
    ordered = sorted(edits, key=lambda e: (e[0], e[1]), reverse=True)
    # quadfix false positive: reports O(n^3), but the loops here are never three deep. The
    # common path is one pass plus one join, linear; only the overlap fallback below is
    # O(edits * len(src)).
    pieces, pos = [], len(data)  # last piece first: one join instead of a copy per edit
    for start, end, text, *_ in ordered:
        if end > pos:  # overlapping edits: apply one at a time on the shifting buffer
            for start, end, text, *_ in ordered:
                data = data[:start] + text.encode() + data[end:]
            pieces = [data]
            break
        pieces += [data[end:pos], text.encode()]
        pos = start
    else:
        pieces.append(data[:pos])
        pieces.reverse()
    return b"".join(pieces).decode()


def _with_imports(src: str, replacements: list[str]) -> str:
    """src plus the import lines its replacement sources need."""
    needed = {}
    for rep_src in replacements:
        if "deque(" in rep_src:
            needed["deque"] = "from collections import deque"
        if "heapq." in rep_src:
            needed["heapq"] = "import heapq"
        if "accumulate(" in rep_src:
            needed[ACCUMULATE] = "from itertools import accumulate"
    return ensure_imports(src, needed)


@as_caller()
def _write_out(out: str, src: str) -> None:
    """Write the --rewrite copy; a relative path is relative to the caller's directory."""
    os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(src)


def write_rewrite(
    path: str,
    src: str,
    edits: list,
    opts,
    originals: dict | None = None,
    models: dict | None = None,
    columns: dict | None = None,
) -> list[dict]:
    """Write the patched copy, then re-import it and check every rewritten
    function: against its spec (tests), for growth, and with --prove against the
    ORIGINAL function (translation validation with Z3). Rewrites that fail are
    withheld: the file is written again without them."""
    # quadfix false positive: reports O(n^2) for the check of each edit, but it runs one function
    # on its own spec's fixed cases: linear in the number of edits.
    if not edits:
        return []
    new_src = _rewritten_source(src, edits)
    ts_parse(new_src)  # must parse cleanly
    compile(new_src, opts.rewrite, "exec")  # and compile
    _write_out(opts.rewrite, new_src)
    results = []
    try:
        namespace = load_target(opts.rewrite, new_src, opts.budget, None, path)
    except KeyboardInterrupt:
        raise
    except BaseException as exc:  # noqa: BLE001 - withhold every rewrite, don't crash
        return _withhold_all(src, edits, opts, f"{type(exc).__name__}: {exc}")
    seen_keys = set()  # one edit group (several byte edits) verifies once
    for _s, _e, _t, qualname, spec_name, origin, _r in edits:
        if qualname in seen_keys:
            continue
        seen_keys.add(qualname)
        if FRAGMENT_MARK in qualname:
            results.append(
                verify_fragment_edit(
                    qualname, spec_name, origin, namespace, originals, models, opts
                )
            )
            continue
        original = (originals or {}).get(qualname)
        fn = column_view(callable_of(namespace, qualname), (columns or {}).get(qualname))
        results.append(_verify_rewritten(fn, qualname, spec_name, origin, original, opts))
    _withhold_failed(src, edits, results, opts)
    return results


WIDEN_BUDGET = 200_000  # lines per widened run: spec cases are small, stalls stay cheap
NAN_MARK = "<nan>"  # every NaN in a widened result compares equal to every other


def _nan_marked(x):
    """x with each NaN float inside lists, tuples and dict values replaced by
    NAN_MARK: [nan] == [nan] is False for two fresh NaN objects."""
    if isinstance(x, float):
        return NAN_MARK if x != x else x
    # exact types only: a namedtuple or list subclass is compared as it is
    if type(x) in (list, tuple):
        return type(x)(_nan_marked(v) for v in x)
    if type(x) is dict:
        return {k: _nan_marked(v) for k, v in x.items()}
    return x


@held_tracer()
def widened_difference(old_fn: Callable, new_fn: Callable, spec, budget: int):
    """(first difference, its item kind, cases compared) between the original
    and the rewrite on the spec's cases with str, NaN, tuple, set or list items.
    Spec cases are ints: a rewrite can agree there and still differ here, e.g.
    a monotonic stack on NaN. One side over budget is inconclusive: a
    difference. Both over budget (`while a != b` on NaN never ends) shows no
    difference and checks nothing: the rest of that kind is skipped, uncounted,
    so a stalling original costs two runs, not two per case."""
    # quadfix false positive: reports O(n*spec) for the comprehension inside the loop, but it lists
    # the two sides once, just before returning; the loop is one pass over the spec's fixed widened
    # cases, each run line-budgeted.
    budget = min(budget, WIDEN_BUDGET)
    checked = 0
    stalled = set()
    for kind, args in widened_cases(spec):
        if kind in stalled:
            continue
        old, _ = trace_run(old_fn, args, budget)
        new, _ = trace_run(new_fn, args, budget)
        if is_unknown(old) and is_unknown(new):
            stalled.add(kind)
            continue
        if is_unknown(old) or is_unknown(new):
            over = [n for n, b in (("the original", old), ("the rewrite", new)) if is_unknown(b)]
            note = " and ".join(over) + " exceeded the budget"
            return Counterexample(args, old[1], new, note), kind, checked
        if not same_behaviour(_nan_marked(new), _nan_marked(old)):
            return Counterexample(args, old[1], new), kind, checked
        checked += 1
    return None, None, checked


def _widened_failure(entry: dict, fn, original, spec_name: str, budget: int) -> None:
    """Fail the row when the rewrite differs from the original on wider items."""
    changed = argument_differences(original, fn, spec_named(spec_name), budget)
    if changed:
        args, old, new = changed[0]
        entry["verified"] = False
        entry["counterexample"] = f"f{args!r} left {old[1]!r}, the rewrite {new[1]!r}"
        return
    cex, kind, checked = widened_difference(original, fn, spec_named(spec_name), budget)
    entry["checked"] += checked
    what = f"{kind.value} items" if kind else "a tuple or range"
    if cex is None:
        others = container_differences(original, fn, spec_named(spec_name), budget)
        cex = next(iter(others.values()), None)
    if cex is None:
        return
    entry["verified"] = False
    entry["counterexample"] = f"original and rewrite differ on {what}: {cex}"


INT_GUARD_NOTE = "int-guarded"  # origin suffix: non-int items run the original body
SORTED_FACT = "{p} == sorted({p})"  # guard condition for specs.sorted_args
ITEM_FLOOR_FACT = "min({p}, default={floor}) >= {floor}"  # and for specs.item_floors
DISTINCT_FACT = "len(set({p})) == len({p})"  # and for specs.distinct_args
MARGIN_FACT = "max({p}, default={margin}) <= len({p}){margin_term}"  # and for specs.item_margins
COLUMN_GUARD_NOTE = "attribute-guarded"
FLOOR_GUARD_NOTE = (
    "floor-guarded"  # origin suffix: scalars below the verified floor run the original
)
LIST_GUARD_NOTE = "list-guarded"  # origin suffix: a tuple or range runs the original
LIST_ONLY = "{{args[{i}]}}.__class__ is list"  # guard condition for a container difference
ROW_WIDTH = (  # and for specs.row_widths
    "all(_v.__class__ in (list, tuple) and len(_v) == {width} for _v in {{args[{i}]}})"
)
SCALAR_ORDER = "{{args[{i}]}} <= {{args[{j}]}}"  # and for specs.scalar_orders
GUARD_ITEM = "_v"  # loop name inside the generated guard
GUARD_ROW = "_r"  # row name inside a nested-list guard
INT_ITEMS = f"all({GUARD_ITEM}.__class__ in (int, bool) for {GUARD_ITEM} in {{}})"
# keyed rows below this many keep the original: the column check and sorted()
# cost what a bubble sort of a few rows does (measured 1.0-1.1x at n = 10,
# 0.46-0.76x at 11); a column rejected at its last row costs 1.45x at 11..16,
# 1.03x at 64
KEYED_ROWS_MIN = 11
# ArgShape.FLAT for a spec with a min_len: its length first, then the items
LONG_FLAT_GUARD = "{p}.__class__ is list and len({p}) >= {min_len} and " + INT_ITEMS.format("{p}")
SHAPE_GUARDS = {
    # a -> "a.__class__ is list and all(_v.__class__ in (int, bool) for _v in a)"
    ArgShape.FLAT: "{p}.__class__ is list and " + INT_ITEMS.format("{p}"),
    # rows of exact ints, each row a list
    ArgShape.NESTED: (
        "{p}.__class__ is list and all("
        f"{GUARD_ROW}.__class__ is list and {INT_ITEMS.format(GUARD_ROW)} "
        f"for {GUARD_ROW} in {{p}})"
    ),
    # ints beside strings: [1, "a"] passes, [1, "a", 2.0] does not
    ArgShape.INT_STR: (
        "{p}.__class__ is list and all("
        f"{GUARD_ITEM}.__class__ in (int, bool, str) for {GUARD_ITEM} in {{p}})"
    ),
    # ints beside floats: [1, 0.5] passes, [1, 0.5, "a"] does not
    ArgShape.INT_FLOAT: (
        "{p}.__class__ is list and all("
        f"{GUARD_ITEM}.__class__ in (int, bool, float) for {GUARD_ITEM} in {{p}})"
    ),
    ArgShape.INT_STR_FLOAT: (
        "{p}.__class__ is list and all("
        f"{GUARD_ITEM}.__class__ in (int, bool, str, float) for {GUARD_ITEM} in {{p}})"
    ),
    # ints and flat int tuples: [(0, 1), 2] passes, [((0,), (0,))] does not
    ArgShape.TUPLE_ROWS: (
        "{p}.__class__ is list and all("
        f"{GUARD_ROW}.__class__ in (int, bool) or {GUARD_ROW}.__class__ is tuple "
        f"and {INT_ITEMS.format(GUARD_ROW)} for {GUARD_ROW} in {{p}})"
    ),
    ArgShape.BYTES: "{p}.__class__ is bytes",
    ArgShape.TEXT: "{p}.__class__ is str",
    ArgShape.SCALAR: "{p}.__class__ in (int, bool)",
    # any depth: a module-level checker (int_tree_source) walks it
    ArgShape.TREE: "{p}.__class__ is list and {tree}({p})",
    ArgShape.TUPLE_TREE: "{p}.__class__ is list and {tuple_tree}({p})",
    # dict rows keyed by a str argument, an exact int under that key in every row
    ArgShape.KEYED_ROWS: (
        f"{{p}}.__class__ is list and {{key}}.__class__ is str and len({{p}}) >= {KEYED_ROWS_MIN} "
        f"and all({GUARD_ROW}.__class__ is dict and {{key}} in {GUARD_ROW} "
        f"and {GUARD_ROW}[{{key}}].__class__ in (int, bool) for {GUARD_ROW} in {{p}})"
    ),
}
# ItemOrder.TOTAL widens FLAT: NaN-free floats beside ints, str or bytes alone, flat
# tuples or lists of those (ordered_tuples_source) or frozensets of those that nest
# (frozenset_chain_source), where `<` is a total order (a sort agrees with
# sorted()); [1.0, nan] fails `_v == _v`.
# Exact ints are tried first, so an int list costs what the plain FLAT guard does;
# floats and str below TOTAL_ORDER_MIN items keep the original (the extra scans
# cost more than a bubble sort of 3: measured 1.2-3.7x at n <= 3, 0.5x at n = 8).
TOTAL_ORDER_MIN = 4
# bytes come after three failed scans: below 8 the guard costs more than a
# bubble sort saves (measured 1.5-1.8x at n = 4, 1.04-1.13x at 6, 0.70x at 8)
TOTAL_BYTES_MIN = 8
# the tuple checker is a Python loop: below 16 tuples it costs more than a bubble
# sort saves (measured 1.1-1.5x at n = 4..10, 1.06x on sorted input at 12, 0.7x at 16)
TOTAL_TUPLES_MIN = 16
# the chain checker breaks even near 12 sets (sorted chain: 1.38x at 8, 0.71x at
# 16), but a list it rejects late pays it on top of the original (1.47x at 16,
# 1.32x at 24, 1.04x at 128): 24 bounds that cost
TOTAL_CHAIN_MIN = 24
TOTAL_ORDER_EVIDENCE = (
    Widening.STR,
    Widening.TUPLE,
    Widening.LIST,
)  # kinds the rewrite must agree on
TOTAL_ORDER_GUARD = (
    "{p}.__class__ is list and ("
    + INT_ITEMS.format("{p}")
    + f" or len({{p}}) >= {TOTAL_ORDER_MIN} and (all({GUARD_ITEM}.__class__ in (int, bool, float) and {GUARD_ITEM} == {GUARD_ITEM} "
    f"for {GUARD_ITEM} in {{p}}) or all({GUARD_ITEM}.__class__ is str for {GUARD_ITEM} in {{p}})"
    f" or len({{p}}) >= {TOTAL_TUPLES_MIN} and {{ordered}}({{p}})"
    f" or len({{p}}) >= {TOTAL_CHAIN_MIN} and {{chain}}({{p}})"
    f" or len({{p}}) >= {TOTAL_BYTES_MIN} and all({GUARD_ITEM}.__class__ is bytes for {GUARD_ITEM} in {{p}})))"
)
INT_TREE_SUFFIX = "_int_tree"  # checker name: the helper's name plus this
INT_TUPLE_TREE_SUFFIX = "_int_tuple_tree"  # same, for lists of tuples
ORDERED_TUPLES_SUFFIX = "_ordered_tuples"  # TOTAL_ORDER_GUARD's tuple checker
FROZENSET_CHAIN_SUFFIX = "_frozenset_chain"  # and its frozenset checker
KEYED_COLUMN_SUFFIX = "_keyed_column"  # KEYED_ROWS_TOTAL_GUARD's checker
# ItemOrder.TOTAL widens KEYED_ROWS: the key column may also hold NaN-free floats
# beside ints, or str alone (keyed_column_source)
KEYED_ROWS_TOTAL_GUARD = (
    f"{{p}}.__class__ is list and len({{p}}) >= {KEYED_ROWS_MIN} and {{keyed}}({{p}}, {{key}})"
)


def int_tree_source(name: str, nodes: Nodes = Nodes.LISTS) -> str:
    """A function `name(x)`: x is an acyclic tree of `nodes` containers whose
    leaves are exact int/bool. Iterative (deep trees pass the recursion limit);
    a node on its own path is a cycle and fails, so the original body handles it."""
    node_test = (
        "v.__class__ is not list"
        if nodes is Nodes.LISTS
        else "v.__class__ is not list and v.__class__ is not tuple"
    )
    return f"""def {name}(x):
    on_path, done = set(), set()
    stack = [(x, False)]
    while stack:
        v, leaving = stack.pop()
        if leaving:
            on_path.discard(id(v))
            done.add(id(v))
        elif v.__class__ in (int, bool):
            continue
        elif {node_test} or id(v) in on_path:
            return False
        elif id(v) not in done:
            on_path.add(id(v))
            stack.append((v, True))
            stack.extend((c, False) for c in v)
    return True
"""


def ordered_tuples_source(name: str) -> str:
    """A function `name(x)`: every item of x is an exact tuple, or every item an
    exact list (a list and a tuple do not compare), of exact int/bool, NaN-free
    float or str, with one kind (number or str) per position across all items,
    so every comparison sorted() makes is defined and total:
    [(1, "a"), (0,)] and [[1, "a"], [0]] pass; [(1,), ("a",)], [(nan,)] and
    [[1], (0,)] fail."""
    # column by column in C (zip_longest, set(map(type, ...))); only float
    # columns are scanned in Python (NaN). `gap` pads short rows: a bare
    # object() item is one more `object` than there are gaps, counted in C once
    # the other kinds are known builtins (their == cannot run user code)
    return f"""def {name}(x):
    from itertools import zip_longest

    if not x:
        return True
    row = x[0].__class__
    if row is not tuple and row is not list:
        return False
    if not set(map(type, x)) <= {{row}}:
        return False
    gap = object()
    for col in zip_longest(*x, fillvalue=gap):
        types = list(map(type, col))
        kinds = set(types)
        kinds.discard(object)
        if kinds <= {{int, bool, float}}:
            if float in kinds and not all(v == v for v in col if type(v) is float):
                return False
        elif kinds != {{str}}:
            return False
        if types.count(object) != col.count(gap):
            return False
    return True
"""


def frozenset_chain_source(name: str) -> str:
    """A function `name(x)`: every item of x is an exact frozenset, or every
    item an exact set, of exact int/bool, NaN-free float or str, and the sets
    nest (each, by size, a subset of the next). `<` on sets is only a partial
    order; on a chain it is total, so every correct sort agrees with sorted():
    [{1, 2}, {}, {1}] passes, [{1}, {2}] (incomparable) fails."""
    # every step runs in C (map, union, sorted): a rejected list costs the
    # original little; only float items are scanned in Python (NaN)
    return f"""def {name}(x):
    row = x[0].__class__ if x else frozenset
    if row is not frozenset and row is not set:
        return False
    if not set(map(type, x)) <= {{row}}:
        return False
    # O(1) early out: two incomparable sets (an antichain such as [{1}, {2}])
    if len(x) > 1 and not (x[0] <= x[1] or x[1] <= x[0]):
        return False
    items = frozenset().union(*x)
    kinds = set(map(type, items))
    if not kinds <= {{int, bool, float, str}}:
        return False
    if float in kinds and not all(v == v for v in items if type(v) is float):
        return False
    by_size = sorted(x, key=len)
    return all(map(row.issubset, by_size, by_size[1:]))
"""


def keyed_column_source(name: str) -> str:
    """A function `name(x, k)`: k is an exact str, every item of x an exact dict
    holding k, and the values under k are exact int/bool and NaN-free float, or
    str alone, so `<` on them is total and sorted() agrees with any stable sort:
    ([{"a": 1, "b": None}, {"a": 0.5}], "a") passes; a NaN, a str beside a
    number, a dict subclass or a row without k fails. Other fields are never
    compared, so they are not checked."""
    # all in C (map over unbound dict methods, ne(v, v) is True for NaN only,
    # without the identity shortcut `in` takes). An unhashable k fails the
    # str test before any lookup
    return f"""def {name}(x, k):
    if k.__class__ is not str or not set(map(type, x)) <= {{dict}}:
        return False
    keys = [k] * len(x)
    if not all(map(dict.__contains__, x, keys)):
        return False
    col = list(map(dict.__getitem__, x, keys))
    kinds = set(map(type, col))
    if not kinds <= {{int, bool, float}}:
        return kinds == {{str}}
    if float not in kinds:
        return True
    from operator import ne

    return not any(map(ne, col, col))
"""


def _and_clauses(ordered: list, alts: list[str], only: ArgShape, clauses: list[str]) -> list[str]:
    """The alternatives, with `clauses` joined after the one for shape `only`."""
    return [
        " and ".join([alt, *clauses]) if shape is only else alt
        for shape, alt in zip(ordered, alts, strict=True)
    ]


def _int_guard(
    params: list[tuple[str, set]],
    items: ItemOrder = ItemOrder.EXACT_INT,
    tree_check: str | None = None,
    tuple_tree_check: str | None = None,
    ordered_check: str | None = None,
    chain_check: str | None = None,
    key_of: dict[str, str] | None = None,
    keyed_check: str | None = None,
    floors: dict[str, int] | None = None,
    facts: dict[str, list[str]] | None = None,
    min_len: int = 0,
) -> str:
    """Condition that every (parameter, shapes) holds exact ints in one of the
    shapes the spec's cases verified; several shapes join with `or`. A TREE
    shape calls `tree_check`, a TUPLE_TREE one `tuple_tree_check`: both
    int_tree_source functions. ItemOrder.TOTAL turns FLAT into TOTAL_ORDER_GUARD,
    which calls `ordered_check` (an ordered_tuples_source function) and
    `chain_check` (a frozenset_chain_source function). A KEYED_ROWS parameter
    names its key argument in `key_of`; ItemOrder.TOTAL checks its key column
    with `keyed_check` (a keyed_column_source function). A SCALAR parameter in
    `floors` must also reach its floor, after the type check:
    `k.__class__ in (int, bool) and k >= 1`. A FLAT parameter's `facts` (see
    _list_facts) join its alternative the same way. With `min_len` a FLAT
    parameter must hold that many items (Spec.min_len), checked before them."""
    # quadfix false positive: reports O(n^2) for the nested loops, but each parameter's shapes are a
    # subset of the fixed ArgShape enum: linear in the parameters.
    templates = dict(SHAPE_GUARDS)
    if min_len:
        templates[ArgShape.FLAT] = LONG_FLAT_GUARD.replace("{min_len}", str(min_len))
    if items is ItemOrder.TOTAL:
        templates[ArgShape.FLAT] = TOTAL_ORDER_GUARD
        templates[ArgShape.KEYED_ROWS] = KEYED_ROWS_TOTAL_GUARD
    key_of = key_of or {}
    floors = floors or {}
    facts = facts or {}

    parts = []
    for p, shapes_ in params:
        if ArgShape.KEYED_ROWS in shapes_ and p not in key_of:
            raise ValueError(f"keyed rows {p} need a key argument after them")
        ordered = sorted(shapes_, key=lambda s: s.value)
        alts = [
            templates[shape].format(
                p=p,
                tree=tree_check,
                tuple_tree=tuple_tree_check,
                ordered=ordered_check,
                chain=chain_check,
                key=key_of.get(p),
                keyed=keyed_check,
            )
            for shape in ordered
        ]
        floor = [f"{p} >= {floors[p]}"] if p in floors else []
        alts = _and_clauses(ordered, alts, ArgShape.SCALAR, floor)
        alts = _and_clauses(ordered, alts, ArgShape.FLAT, facts.get(p, []))
        parts.append(alts[0] if len(alts) == 1 else "(" + " or ".join(alts) + ")")
    return " and ".join(parts)


def _first_statement(fn_node):
    """First body statement after the docstring; ValueError when there is none
    or the body shares the `def` line (no indentation to insert at)."""
    body = fn_node.child_by_field_name("body")
    if body.start_point[0] == fn_node.start_point[0]:
        raise ValueError("one-line function: no line for the int guard")
    stmts = body.named_children
    doc = (
        stmts[0].type == "expression_statement"
        and bool(stmts[0].named_children)
        and stmts[0].named_children[0].type == "string"
    )
    if len(stmts) <= doc:
        raise ValueError("no statement after the docstring for the int guard")
    return stmts[int(doc)]


def _guarded_params(spec, args: list[str], positions: dict, items: ItemOrder):
    """(parameter, shapes) pairs to guard and each floored scalar's floor, e.g.
    ([("width", {SCALAR})], {"width": 1}) for window under ItemOrder.ANY: items
    need no check there, only the floored scalars are guarded."""
    floors = {args[i]: f for i, f in scalar_floors(spec).items() if i < len(args)}
    guarded = [(args[i], positions[i]) for i in sorted(positions) if i < len(args)]
    if items is ItemOrder.ANY:
        guarded = [(p, {ArgShape.SCALAR}) for p, _shapes in guarded if p in floors]
    return guarded, floors


def _guard_note(items: ItemOrder, column_conditions: list[str]) -> str:
    if items is not ItemOrder.ANY:
        return INT_GUARD_NOTE
    return COLUMN_GUARD_NOTE if column_conditions else FLOOR_GUARD_NOTE


def caller_params(t: TargetFunction) -> list[str]:
    """The parameters a caller fills: without an ignored self or cls."""
    return param_names(t.node)[t.receivers :]


def _column_edits(t: TargetFunction, args: list[str], name: str, pad: str):
    """(arguments of the helper, helper sources, statements before the guard,
    guard conditions) for t's columns: `items` becomes `_quadfix_f_column0`, a local
    holding its prices, or None when they cannot be read ahead."""
    args = list(args)
    sources, before, conditions = "", "", []
    for i, attribute in t.columns.items():
        if i >= len(args):
            continue
        reader = f"{name}{COLUMN_SUFFIX}_of{i}"
        local = f"{name}{COLUMN_SUFFIX}{i}"
        sources += column_source(reader, attribute) + "\n\n"
        before += f"{local} = {reader}({args[i]})\n{pad}"
        conditions.append(f"{local} is not None")
        args[i] = local
    return args, sources, before, conditions


def _checker_sources(name: str, guarded: list[tuple], items: ItemOrder) -> str:
    """The checkers that go with helper `name`, only those its guard calls."""
    used: set[ArgShape] = set().union(*(shapes_ for _p, shapes_ in guarded))
    total = items is ItemOrder.TOTAL
    sources = []
    if ArgShape.TREE in used:
        sources.append(int_tree_source(name + INT_TREE_SUFFIX))
    if ArgShape.TUPLE_TREE in used:
        sources.append(int_tree_source(name + INT_TUPLE_TREE_SUFFIX, Nodes.LISTS_AND_TUPLES))
    if total and ArgShape.FLAT in used:
        sources.append(ordered_tuples_source(name + ORDERED_TUPLES_SUFFIX))
        sources.append(frozenset_chain_source(name + FROZENSET_CHAIN_SUFFIX))
    if total and ArgShape.KEYED_ROWS in used:
        sources.append(keyed_column_source(name + KEYED_COLUMN_SUFFIX))
    return "".join(source + "\n\n" for source in sources)


def _timed_faster(old: dict, new: dict) -> bool:
    """By the clock: a lower slope, and no slower at the largest size both reached.
    Prefix doubling has the lower slope against sorted rotation copies, whose cost is
    in C, but takes 3 times as long at 4,000 characters and wins from about 16,000."""
    if old["slope"] is None or new["slope"] is None:
        return False
    if new["slope"] >= old["slope"] - SLOPE_MARGIN:
        return False
    sizes = set(old["sizes"]) & set(new["sizes"])
    if not sizes:
        return True
    n = max(sizes)
    return new["seconds"][new["sizes"].index(n)] <= old["seconds"][old["sizes"].index(n)]


def _own_helper(t) -> str:
    """The helper guarded_edits adds for a function: `Box.f` -> `_quadfix_Box__f`."""
    return HELPER_PREFIX + t.qualname.replace(".", "__")


def _is_rewritten(t) -> bool:
    """A helper --rewrite made, or a function that calls its own."""
    return t.qualname.startswith(HELPER_PREFIX) or f"{_own_helper(t)}(" in ts_text(t.node)


def _helper_call(name: str, args: list[str], written: int | None, pad: str) -> str:
    """The guarded branch: `return helper(a)`, or the list written back and returned."""
    call = f"{name}({', '.join(args)})"
    if written is None:
        return f"return {call}"
    return f"{args[written]}[:] = {call}\n{pad}    return {args[written]}"


def _late_conditions(args: list[str], relations, optional) -> list[str]:
    """The guard's last conditions, over all arguments: "{args[1]} <= {args[0]}"."""
    return [r.format(args=args) for r in relations or ()] + list(optional or ())


def guarded_edits(
    src: str,
    t,
    spec_name: str,
    rep_src: str,
    origin: str,
    items: ItemOrder = ItemOrder.EXACT_INT,
    facts: dict[int, list[str]] | None = None,
    relations: list[str] | None = None,
    written: int | None = None,
    optional: list[str] | None = None,
) -> list[tuple]:
    """The replacement as a module-level helper, plus above the original body
    `if <every list, row list, tree, bytes or scalar argument holds exact ints>:
    return helper(...)`.
    Spec cases are ints: other items (NaN, sets, str) run the original, unchanged;
    ItemOrder.TOTAL also admits NaN-free floats and str (TOTAL_ORDER_GUARD).
    `facts` (from _list_facts) are further conditions per list argument, `relations`
    (LIST_ONLY, SCALAR_ORDER) come last, over all arguments: "{args[1]} <= {args[0]}".
    `written` (from _written_argument) is the list the original changes and returns:
    `a[:] = helper(a)`, then `return a`. `optional` (from _optional_conditions) keeps the
    original for a parameter the replacement does not take."""
    first = _first_statement(t.node)
    args = caller_params(t)[: len(param_names(ts_function(ts_parse(rep_src))))]
    name = _own_helper(t)
    pad = " " * first.start_point[1]
    args, readers, before, conditions = _column_edits(t, args, name, pad)
    positions = widened_shapes(spec_named(spec_name))
    guarded, floors = _guarded_params(spec_named(spec_name), args, positions, items)
    last = _late_conditions(args, relations, optional)
    if not (guarded or conditions or last):
        raise ValueError("no list argument to guard")

    check = name + INT_TREE_SUFFIX
    tuple_check = name + INT_TUPLE_TREE_SUFFIX
    ordered = name + ORDERED_TUPLES_SUFFIX
    chain = name + FROZENSET_CHAIN_SUFFIX
    keyed = name + KEYED_COLUMN_SUFFIX
    # a keyed row list is indexed by the argument after it: sort_by_key(rows, k)
    key_of = {args[i]: args[i + 1] for i in positions if i + 1 < len(args)}
    cond = _int_guard(
        guarded,
        items,
        tree_check=check,
        tuple_tree_check=tuple_check,
        ordered_check=ordered,
        chain_check=chain,
        key_of=key_of,
        keyed_check=keyed,
        floors=floors,
        min_len=spec_named(spec_name).min_len,
        facts={args[i]: [c.format(p=args[i]) for c in cs] for i, cs in (facts or {}).items()},
    )
    cond = " and ".join([*conditions, *([cond] if cond else []), *last])
    guard = f"{before}if {cond}:\n{pad}    {_helper_call(name, args, written, pad)}\n{pad}"
    pos = top_level_start(t.node)
    list_only = bool(last) and not guarded and not conditions
    note = LIST_GUARD_NOTE if list_only else _guard_note(items, conditions)
    origin = f"{origin}, {note}"

    helpers = readers + helper_source(rep_src, name) + "\n\n"
    helpers += _checker_sources(name, guarded, items)
    return [
        (pos, pos, helpers, t.qualname, spec_name, origin, rep_src),
        (first.start_byte, first.start_byte, guard, t.qualname, spec_name, origin, ""),
    ]


@held_tracer()
def cases_differ(old_fn: Callable, new_fn: Callable, cases: list[tuple], budget: int) -> bool:
    """Do the original and the rewrite differ on inputs the spec never verified?
    One side over budget is a difference; both over budget shows none and ends the
    probe, as in widened_difference."""
    budget = min(budget, WIDEN_BUDGET)
    for args in cases:
        old, _ = trace_run(old_fn, args, budget)
        new, _ = trace_run(new_fn, args, budget)
        if is_unknown(old) and is_unknown(new):
            return False
        if not same_behaviour(new, old):
            return True
    return False


def _with_arguments(fn: Callable) -> Callable:
    """fn that returns (its result, its arguments after the call, which of them the
    result is): an in-place sort of [2, 1] gives ([1, 2], ([1, 2],), [0])."""

    def call(*args):
        result = fn(*args)
        return result, args, [i for i, x in enumerate(args) if x is result and type(x) is list]

    return call


@held_tracer()
def argument_differences(old_fn: Callable, new_fn: Callable, spec, budget: int) -> list[tuple]:
    """(case, the original's _with_arguments, the rewrite's) where the arguments end up
    different. Calls that raise or run over are compared elsewhere."""
    # quadfix false positive: reports O(n*spec) for two line-budgeted runs per case, but the
    # cases are a fixed sample of the spec's.
    budget = min(budget, WIDEN_BUDGET)
    pair = _with_arguments(old_fn), _with_arguments(new_fn)
    found = []
    for args in argument_cases(spec):
        (old_status, old), (new_status, new) = (trace_run(fn, args, budget)[0] for fn in pair)
        if old_status == new_status == "ok" and not same_behaviour(new[1], old[1]):
            found.append((args, old, new))
    return found


def _written_argument(fn: Callable, rep_fn: Callable, spec, n_args: int, budget: int) -> int | None:
    """The list argument the original changes in place and returns, None when the rewrite
    leaves the arguments as the original does. Any other change refuses the rewrite: the
    caller of `sort(a)` would go on with an unsorted `a`."""
    # quadfix false positive: reports O(n^2) for cases x arguments, but both are fixed: a
    # sample of the spec's cases, of at most four arguments each.
    found = argument_differences(fn, rep_fn, spec, budget)
    if not found:
        return None
    args, old, _new = found[0]
    returned = set.intersection(*(set(o[2]) for _, o, _ in found))
    for i in sorted(returned):
        # nothing but argument i changed, and the rewrite changed nothing
        rest = [(a[:i] + a[i + 1 :], o[1][:i] + o[1][i + 1 :], n[1], a) for a, o, n in found]
        if i < n_args and all(same_behaviour(o, a) and same_behaviour(n, w) for a, o, n, w in rest):
            return i
    raise ValueError(f"the original changes its argument: f{args!r} leaves {old[1]!r}")


def below_floor_differs(old_fn: Callable, new_fn: Callable, spec, i: int, floor: int, budget: int):
    """cases_differ on items of argument i below the smallest one the spec verified."""
    return cases_differ(old_fn, new_fn, below_floor_cases(spec, i, floor), budget)


def _probed_facts(spec) -> list[tuple[int, str, list[tuple]]]:
    """(list argument, guard condition, cases that break it) for each fact the
    spec's cases share: missing_number has a floor, no repeats and a margin."""
    floors = [
        (i, ITEM_FLOOR_FACT.replace("{floor}", str(low)), below_floor_cases(spec, i, low))
        for i, low in item_floors(spec).items()
    ]
    distinct = [(i, DISTINCT_FACT, repeated_cases(spec, i)) for i in sorted(distinct_args(spec))]
    margins = [
        (
            i,
            MARGIN_FACT.replace("{margin}", str(m)).replace("{margin_term}", f" - {-m}" * (m < 0)),
            above_margin_cases(spec, i, m),
        )
        for i, m in item_margins(spec).items()
    ]
    return floors + distinct + margins


def _row_conditions(fn: Callable, rep_fn: Callable, spec, n_args: int, budget: int) -> list[str]:
    """ROW_WIDTH conditions the rewrite needs: "all rows distinct" passes for "the closest
    pair of points is not 0", which reads two items of a row. A width the original
    itself fails on is not compared."""
    # quadfix false positive: reports O(spec^2) for arguments x cases, but a spec has at most
    # a few arguments and a fixed sample of cases.
    found = []
    for i, width in row_widths(spec).items():
        cases = [(i, args) for args in other_width_cases(spec, i)] if i < n_args else []
        if _first_differences(fn, rep_fn, cases, budget):
            found.append(ROW_WIDTH.format(i=i, width=width))
    return found


def _broken_orders(fn: Callable, rep_fn: Callable, spec, n_args: int, budget: int) -> list[str]:
    """SCALAR_ORDER conditions the rewrite needs: `r <= n` for an ncr that returns 0
    above n, where math.factorial raises."""
    return [
        SCALAR_ORDER.format(i=i, j=j)
        for i, j in scalar_orders(spec)
        if max(i, j) < n_args and cases_differ(fn, rep_fn, broken_order_cases(spec, i, j), budget)
    ]


@held_tracer()
def container_differences(old_fn: Callable, new_fn: Callable, spec, budget: int) -> dict:
    """List argument -> first case where the original takes a tuple or range there and
    the rewrite answers otherwise: `two_sum(range(5), 1)` raised TypeError. A container
    the original itself fails on is not compared: no caller can rely on it."""
    return _first_differences(old_fn, new_fn, container_cases(spec), budget)


@held_tracer()
def _first_differences(
    old_fn: Callable, new_fn: Callable, cases: list[tuple[int, tuple]], budget: int
) -> dict:
    """Argument -> its first case where the original returns and the rewrite differs."""
    budget = min(budget, WIDEN_BUDGET)
    found: dict[int, Counterexample] = {}
    for i, args in cases:
        if i in found:
            continue
        old, _ = trace_run(old_fn, args, budget)
        if old[0] != "ok":
            continue
        new, _ = trace_run(new_fn, args, budget)
        if not same_behaviour(new, old):
            found[i] = Counterexample(args, old[1], new)
    return found


def _list_facts(fn: Callable, rep_fn: Callable, spec, n_args: int, budget: int) -> dict:
    """List argument position -> guard conditions for what the spec's cases imply
    and the rewrite needs, e.g. {0: ["{p} == sorted({p})"]} for binary_search.
    Sorted lists are always checked, the other facts only if a probe shows a need."""
    facts = {i: [SORTED_FACT] for i in sorted(sorted_args(spec)) if i < n_args}
    for i, condition, cases in _probed_facts(spec):
        if i < n_args and cases_differ(fn, rep_fn, cases, budget):
            facts.setdefault(i, []).append(condition)
    return facts


def _measured_linear(dyn: dict) -> bool:
    """Is the original at most ~n by line counts and, where taken, by the clock?"""
    runs = [g for g in (dyn.get("growth"), dyn.get("timing")) if isinstance(g, dict)]
    labels = [g["label"] for g in runs if g["slope"] is not None]
    return bool(labels) and all(degree(label) <= 1 for label in labels)


def _facts_note(t: TargetFunction, spec, facts: dict[int, list[str]], orders: list[str]) -> str:
    """Where a rewrite guarded by list facts applies, in the caller's names."""
    # quadfix false positive: reports O(n^2), but it lists each argument's few facts once.
    params = [
        f"[row.{t.columns[i]} for row in {p}]" if i in t.columns else p
        for i, p in enumerate(caller_params(t))
    ]
    needs = [c.format(p=params[i]) for i, cs in facts.items() for c in cs]
    if spec.min_len:
        needs += [f"len({params[i]}) >= {spec.min_len}" for i in facts]
    needs += [c.format(args=params) for c in orders]
    return f"rewritten only where {' and '.join(needs)}; the rest keep the original"


def _refuse_outside_effect(src: str, node, fn: Callable) -> None:
    """A replacement returns the result alone: `CALLS.append(1)` or a print would go."""
    text = ts_text(node)
    name = ts_text(node.child_by_field_name("name"))
    effect = outside_effect(text, name, fn.__globals__, src)
    if effect:
        raise ValueError(f"the original has an effect outside itself: it {effect}")


MAX_CONSTANTS = 16  # of a function's own constants tried
MAX_LENGTH_CONSTANT = 2000  # `if len(a) > 500`: longer inputs cost too much to run
MAX_CONSTANT_TEXT = 32  # a longer string is a message, not a value compared with


def _constants_in(value) -> Iterator:
    """The ints and texts of a constant, a text's characters too: ("ab", 7) -> ab, a, b, 7."""
    if type(value) is int:
        yield value
    elif type(value) is str and 0 < len(value) <= MAX_CONSTANT_TEXT and " " not in value:
        yield value
        yield from value
    elif isinstance(value, (tuple, list, set, frozenset, dict)) and len(value) <= MAX_CONSTANTS:
        for item in sorted(value, key=repr):
            yield from _constants_in(item)


def _own_constants(fn: Callable, seen: set | None = None) -> dict:
    """Every constant fn, its nested functions, the module functions it calls and the
    globals it reads mention, in order, as dict keys."""
    # quadfix false positive: each function and each constant is visited once: linear.
    seen = set() if seen is None else seen
    found: dict = {}
    codes = [fn.__code__]
    while codes:
        code = codes.pop()
        if code in seen:
            continue
        seen.add(code)
        for const in code.co_consts:
            if inspect.iscode(const):
                codes.append(const)
            elif const != fn.__doc__:
                # `from itertools import permutations` keeps the name as a constant
                values = (c for c in _constants_in(const) if c not in code.co_names)
                found.update(dict.fromkeys(values))
        for value in filter(None, map(fn.__globals__.get, code.co_names)):
            if inspect.isfunction(value) and value.__globals__ is fn.__globals__:
                found |= _own_constants(value, seen)
            else:
                found.update(dict.fromkeys(_constants_in(value)))
    return found


def _constant_difference(old_fn: Callable, new_fn: Callable, cases: list, budget: int):
    """The first case the two answer differently, None without one. A run over budget
    shows nothing."""
    for args in cases:
        old, _ = trace_run(old_fn, args, budget)
        new, _ = trace_run(new_fn, args, budget)
        if not is_unknown(old) and not is_unknown(new) and not same_behaviour(new, old):
            return args
    return None


def _refuse_own_constants(constants: list, fn: Callable, rep_fn: Callable, spec, opts) -> None:
    """`if 99 in a: return None`: the spec's cases hold no 99, so matching them shows
    nothing about it. Tried among the items, and as a length: `if len(a) > 500`."""
    # quadfix false positive: a few constants times a fixed sample of the spec's cases.
    longest = longest_case(spec)
    lengths = [c for c in constants if type(c) is int and longest < c <= MAX_LENGTH_CONSTANT]
    long = [args for c in lengths for args in spec.worst(c + 1, random.Random(c))]
    cases = constant_cases(argument_cases(spec), untried_constants(spec, constants))
    cases = [args for args in cases if above_floors(spec, args)]
    differs = _constant_difference(fn, rep_fn, cases, min(opts.budget, WIDEN_BUDGET))
    differs = differs or _constant_difference(fn, rep_fn, long, opts.budget)
    if differs:
        call = f"f{differs!r}"[:REPR_LIMIT]
        raise ValueError(f"the original treats a constant of its own apart: {call}")


def _text_constant_case(constants: list, fn: Callable, rep_fn: Callable, spec, budget: int):
    """A case with text items, one of them the function's own `"*"`, that the replacement
    answers differently: match("ab", "a*") is not "ab" == "a*"."""
    texts = [c for c in constants if type(c) is str]
    if not texts:
        return None
    base = [args for kind, args in widened_cases(spec) if kind is Widening.STR]
    cases = constant_cases(base[::CONTAINER_STEP], texts)
    return _constant_difference(fn, rep_fn, cases, min(budget, WIDEN_BUDGET))


REPR_LIMIT = 200


def _default_condition(param: str, default) -> str:
    """`negate is False`; `k.__class__ is int and k == 0`: 0 == False, so by type too."""
    if default is None or isinstance(default, bool):
        return f"{param} is {default}"
    if type(default) in (int, float, str):
        return f"{param}.__class__ is {type(default).__name__} and {param} == {default!r}"
    raise ValueError(f"the replacement does not take the parameter {param}")


def _optional_conditions(t, fn: Callable, n_args: int) -> list[str]:
    """What the parameters past the replacement's must be: f was only compared with their
    defaults, so `has_dup(a, negate=True)` keeps the original. Unused ones may be anything."""
    body = t.node.child_by_field_name("body")
    used = {ts_text(n) for n in ts_walk(body) if n.type == "identifier"}
    extra = caller_params(t)[n_args:]
    if not used & set(extra):
        return []
    params = inspect.signature(fn).parameters
    return [_default_condition(p, params[p].default) for p in extra if p in used]


def queue_whole_edit(src, t, fn, rep_fn, spec_name, rep_src, origin, opts, edits, dyn) -> None:
    """Splice the replacement in; if it differs from the original on wider
    items, guard it to int items instead (the original body keeps the rest).
    A list fact the rewrite needs (sorted, items >= 0) is guarded beside them."""
    spec = spec_named(spec_name)
    n_args = len(param_names(ts_function(ts_parse(rep_src))))
    optional = _optional_conditions(t, fn, n_args)
    if _measured_linear(dyn) and any(i < n_args for i in sorted_args(spec)):
        raise ValueError("the replacement needs a sorted list; checking that is O(n), no gain here")
    written = _written_argument(fn, rep_fn, spec, n_args, opts.budget)
    if written is not None and t.columns:
        raise ValueError("the original changes a list of objects in place")
    _refuse_own_constants(t.constants, fn, rep_fn, spec, opts)
    splice = functools.partial(
        guarded_edits, src, t, spec_name, rep_src, origin, written=written, optional=optional
    )
    facts = _list_facts(fn, rep_fn, spec, n_args, opts.budget)
    orders = _broken_orders(fn, rep_fn, spec, n_args, opts.budget)
    orders += _row_conditions(fn, rep_fn, spec, n_args, opts.budget)
    if facts or orders:
        edits.extend(splice(facts=facts, relations=orders))
        dyn["int_guard"] = _facts_note(t, spec, facts, orders)
        return
    text = _text_constant_case(t.constants, fn, rep_fn, spec, opts.budget)
    if text is not None:
        edits.extend(splice(ItemOrder.EXACT_INT))
        dyn["int_guard"] = f"replacement differs on a text of its own: f{text!r}"[:REPR_LIMIT]
        return
    cex, kind, _checked = widened_difference(fn, rep_fn, spec, opts.budget)
    if cex is None:
        edits.extend(
            _any_item_edits(
                src, t, fn, rep_fn, spec_name, rep_src, origin, opts, dyn, written, optional
            )
        )
        return
    # a total-order spec admits floats, str, tuples and lists too, unless str,
    # tuple or list items show a difference
    items = spec.items
    if items is ItemOrder.TOTAL and not total_order_holds(fn, rep_fn, spec, opts.budget):
        items = ItemOrder.EXACT_INT
    edits.extend(splice(items))
    dyn["int_guard"] = f"replacement differs on {kind.value} items: {cex}; those keep the original"


def _any_item_edits(
    src, t, fn, rep_fn, spec_name, rep_src, origin, opts, dyn, written, optional
) -> list[tuple]:
    """Edits of a rewrite that agrees on every item type: the whole body, or a guard on
    what else differs. A scalar the spec never verified below its floor (window's k >= 1)
    and a tuple or range that changes the result keep the original body."""
    spec = spec_named(spec_name)
    n_args = len(param_names(ts_function(ts_parse(rep_src))))
    others = container_differences(fn, rep_fn, spec, opts.budget)
    if others:
        first = next(iter(others.values()))
        dyn["int_guard"] = f"replacement differs: {first}; only a list takes it"

    listed = set(others)
    if written is not None:
        listed.add(written)  # `a[:] = ...` is for a list alone
    floored = any(i < n_args for i in scalar_floors(spec))
    if optional:
        dyn["int_guard"] = f"only for {' and '.join(optional)}; else the original"
    if floored or t.columns or listed or optional:
        lists = [LIST_ONLY.format(i=i) for i in sorted(listed) if i < n_args]
        return guarded_edits(
            src,
            t,
            spec_name,
            rep_src,
            origin,
            ItemOrder.ANY,
            relations=lists,
            written=written,
            optional=optional,
        )
    new_text = splice_function(src, t.node, rep_src, t.receivers)
    if new_text == ts_text(t.node):
        raise ValueError("the function is the replacement already")
    whole = (t.node.start_byte, t.node.end_byte, new_text, t.qualname, spec_name, origin, rep_src)
    return [whole]


def total_order_holds(old_fn: Callable, new_fn: Callable, spec, budget: int) -> bool:
    """old and new agree on every str-, tuple- and list-widened case. With the
    spec's own float, str, tuple and list cases, this is the evidence
    TOTAL_ORDER_GUARD needs to admit str, tuples and lists; one side over budget
    counts as a difference."""
    budget = min(budget, WIDEN_BUDGET)
    for kind, args in widened_cases(spec):
        if kind not in TOTAL_ORDER_EVIDENCE:
            continue
        old, _ = trace_run(old_fn, args, budget)
        new, _ = trace_run(new_fn, args, budget)
        if not same_behaviour(new, old):
            return False
    return True


def replay_stored(fn: Callable, spec_name: str) -> Counterexample | None:
    """First stored counterexample of this spec, from any stage, that fn still
    fails. Rewrite re-verification replays the known-bad inputs before the
    full case set, so a regression found anywhere is caught first."""
    for args, expected in counterexamples_for(spec_name):
        got = run_safe(fn, args)
        if not same_behaviour(got, ("ok", expected)):
            return Counterexample(args, expected, got)
    return None


def _prove(old_fn: Callable, new_fn: Callable, spec_name: str, n: int, timeout: float):
    spec = spec_named(spec_name)
    views = spec.proof_view(old_fn), spec.proof_view(new_fn)
    return prove_equivalent(*views, spec.proof_domain, n, timeout)


def _type_difference(old_fn: Callable, new_fn: Callable, spec, budget: int):
    """The first spec case where the rewrite's result equals the original's but has
    another type (True for 1: it prints differently), or None. verify() compares by
    ==. The original runs only where the rewrite's type is not the oracle's:
    identify() saw the original's types (RETYPED)."""
    for args, expected in spec.iter_cases():
        new = spec.behaviour(new_fn, args)
        if new[0] != "ok" or types_agree(args, new[1], expected):
            continue
        old, _ = trace_run(old_fn, args, budget)
        if same_behaviour(new, old) and not types_agree(args, new[1], old[1]):
            return Counterexample(args, old[1], new)
    return None


@held_tracer()
def _refuse_mixed_types(fn: Callable, rep_fn: Callable, spec, budget: int) -> None:
    """ValueError if fn, whose types no format gives, differs from the replacement."""
    for args, _expected in spec.iter_cases():
        old, _ = trace_run(fn, args, budget)
        new = spec.behaviour(rep_fn, args)
        if same_behaviour(new, old) and not types_agree(args, new[1], old[1]):
            raise ValueError(f"{TYPE_NOTE}: {Counterexample(args, old[1], new)}")


def _verify_rewritten(fn, qualname: str, spec_name: str, origin: str, original, opts) -> dict:
    """Check one rewritten function: spec tests, growth, and with --prove
    equivalence to the ORIGINAL function (translation validation)."""
    cex = replay_stored(fn, spec_name)
    if cex is not None:
        checked = 0
    else:
        cex, checked = spec_named(spec_name).verify(fn)
        if cex is not None and not cex.note:
            record_counterexample(spec_name, cex.args, cex.expected, "rewrite verification")
    # sizes below min_len run the original: a slope across the switch is neither's
    spec = spec_named(spec_name)
    long = [n for n in opts.sizes if n >= spec.min_len]
    growth = measure_target(fn, spec.worst, long if len(long) > 1 else opts.sizes, opts.budget)
    entry = dict(
        function=qualname,
        spec=spec_name,
        origin=origin,
        verified=cex is None,
        checked=checked,
        counterexample=str(cex) if cex else None,
        growth=growth,
        proof=None,
        applied=True,
    )

    # beyond ints: the original is the reference (rule 16: a difference withholds)
    if cex is None and original is not None:
        retyped = _type_difference(original, fn, spec, opts.budget)
        if retyped is None:
            _widened_failure(entry, fn, original, spec_name, opts.budget)
        else:
            entry.update(verified=False, counterexample=f"{TYPE_NOTE}: {retyped}")

    # no --prove, or no original to compare against: tests and growth only
    prove_n = getattr(opts, "prove", None)
    if prove_n is None or original is None:
        return entry

    prove_timeout = getattr(opts, "prove_timeout", 60.0)
    proof = _prove(original, fn, spec_name, prove_n, prove_timeout)
    entry["proof"] = proof.as_dict()
    if proof.status == "counterexample":
        entry["verified"] = False
        entry["counterexample"] = "original and rewrite differ: " + proof.summary()
    return entry


def _withhold_failed(src: str, edits: list, results: list[dict], opts) -> None:
    """Rewrite the output without the edits whose function failed, and mark
    each result applied or withheld."""
    failed = {r["function"] for r in results if not r["verified"]}
    if not failed:
        return

    kept = surviving_edits(edits, failed)
    final_src = _rewritten_source(src, kept) if kept else src
    _write_out(opts.rewrite, final_src)
    kept_keys = {e[3] for e in kept}
    for r in results:
        r["applied"] = r["function"] in kept_keys


def _withhold_all(src: str, edits: list, opts, error: str) -> list[dict]:
    """The rewritten file failed to import: write the original back and report
    every edited function as failed and not applied."""
    _write_out(opts.rewrite, src)

    # one row per edited function, as the verified path reports them
    rows = {}
    for _s, _e, _t, qualname, spec_name, origin, _r in edits:
        rows.setdefault(qualname, (spec_name, origin))
    return [
        dict(
            function=qualname,
            spec=spec_name,
            origin=origin,
            verified=False,
            checked=0,
            counterexample=f"rewritten file failed to import: {error}",
            growth=dict(sizes=[], costs=[], slope=None, label="not measured"),
            proof=None,
            applied=False,
        )
        for qualname, (spec_name, origin) in rows.items()
    ]


def _print_suppression(f: dict) -> None:
    if f["suppression"] is None:
        return
    print(f"   suppressed: {f['suppression'] or NO_REASON}")


def _print_synthesis(d: dict) -> None:
    s = d.get("synthesis")
    if s is None:
        return
    raised = f"; {s['raised']} more raise and were not compared" if s["raised"] else ""
    timed = f", timed {s['timing']['label']}" if "timing" in s else ""
    print(
        f"   candidate: `{s['sketch']}` sketch agrees with this function on {s['checked']} "
        f"inputs ({s['domain']}{raised}); static {s['bound']}, measured "
        f"{s['growth']['label']} (slope {s['growth']['slope']}){timed}; not proven, not applied:"
    )
    for line in s["source"].rstrip().splitlines():
        print(f"      {line}".rstrip())


def print_report(report: dict) -> None:
    # quadfix false positive: reports O(n^2) for the nested loops, but each inner loop prints one
    # function's own lists, so over the report every entry is printed once: linear in the report
    # size.
    print(f"quadfix analysis of {report['file']}")
    if report["parse_errors"]:
        print("  tree-sitter recovered from parse errors (analysis continues):")
        for e in report["parse_errors"]:
            print(f"    {e}")
    if report["import_error"]:
        print(f"  --run: could not import the program: {report['import_error']}")
    if not report["functions"]:
        print("  no functions or top-level loops found")
    for f in report["functions"]:
        params = ", ".join(f["params"]) or "-"
        print(f"\n-- {f['name']}  (line {f['line']})  params: {params}")
        if f.get("suppression") is not None:
            # Suppressed function: only the static finding stands (minimal entry).
            # No bounds line, no hidden costs, no dynamic.
            print(f"   suppressed: {f['suppression'] or NO_REASON}")
            continue
        print(
            f"   loops: {f['loops']} ({f['amortized_loops']} amortized)   "
            f"nested-loop bound: {f['nested_loop_bound']}   "
            f"estimated bound: {f['estimated_bound']}"
            + (f" (from `{f['inherited_from']}`)" if f["inherited_from"] else "")
        )
        _print_suppression(f)
        for e in f["amortization"]:
            print(f"   amortized: {e}")
        for h in f["hidden_costs"]:
            print(f"   hidden cost: line {h['line']}: `{h['code']}` - {h['why']}")
        for h in f["hints"]:
            print(f"   hint: {h}")
        for c in f["caveats"]:
            print(f"   caveat: {c}")
        d = f["dynamic"]
        if not d:
            continue
        if "skipped" in d:
            print(f"   run: skipped ({d['skipped']})")
            continue
        for param, name in d.get("columns", {}).items():
            print(f"   run: reads only `.{name}` of the items of `{param}`: run on those values")
        print(f"   run: {d['identification']}")
        if "input_model" in d:
            print(f"   run: guessed inputs of size n: {d['input_model']}")
        g = d.get("growth")
        if isinstance(g, dict):
            slope = "-" if g["slope"] is None else g["slope"]
            print(
                f"   run: measured {g['label']} (slope {slope}; lines "
                f"{' '.join(map(str, g['costs']))} at n = {g['sizes']})"
            )
        elif g:
            print(f"   run: {g}")
        if "note" in d:
            print(f"   run: {d['note']}")
        if "timing" in d:
            tg = d["timing"]
            print(
                f"   run: timed {tg['label']} (slope {tg['slope']}; worst seconds "
                f"{tg['seconds']} at n = {tg['sizes']})"
            )
        if "replacement" in d:
            r = d["replacement"]
            timed = (
                f", timed {r['timing']['label']} (slope {r['timing']['slope']})"
                if "timing" in r
                else ""
            )
            print(
                f"   replacement: {r['origin']}, static {r['bound']}, measured "
                f"{r['growth']['label']} (slope {r['growth']['slope']}){timed}"
            )
        _print_synthesis(d)
        for fr in d.get("fragments", []):
            print(
                f"   fragment: lines {fr['line']}-{fr['end_line']}: {fr['identification']} "
                f"(inputs {', '.join(fr['inputs'])} -> {fr['output']}); replacement: {fr['origin']}"
            )
            if fr["rewrite"] and fr["rewrite"] != "queued":
                print(f"   fragment rewrite {fr['rewrite']}")
        for m in d.get("mechanical", []):
            lines = ", ".join(map(str, m["lines"])) or "-"
            print(f"   mechanical: lines {lines}: {m['note']}; rewrite {m['rewrite']}")
        if "rewrite_skipped" in d:
            print(f"   rewrite skipped: {d['rewrite_skipped']}")
        if "rewrite_refused" in d:
            print(f"   rewrite refused: {d['rewrite_refused']}")
        if "int_guard" in d:
            print(f"   int guard: {d['int_guard']}")
        if d.get("proof"):
            print(f"   proof (original vs replacement): {d['proof']['summary']}")
    for r in report["rewrites"]:
        status = (
            f"verified on {r['checked']} inputs"
            if r["verified"]
            else f"FAILED: {r['counterexample']}"
        )
        print(
            f"\n   rewrote {r['function']} ({r['spec']}, {r['origin']}): {status}; "
            f"now {r['growth']['label']} (slope {r['growth']['slope']})"
        )
        if r.get("proof"):
            print(f"     proof (original vs rewritten): {r['proof']['summary']}")
        if not r.get("applied", True):
            print("     NOT APPLIED: the output file keeps the original function")


def _input_error(paths: list[str], rewrite: str | None) -> str | None:
    if STDIN_ARG in paths and len(paths) > 1:
        return "- (stdin) cannot be combined with other files"
    if rewrite and len(paths) > 1 and os.path.exists(rewrite) and not os.path.isdir(rewrite):
        return f"--rewrite needs a directory for more than one file: {rewrite}"
    return None


def _read_source(path: str) -> tuple[str, str] | None:
    if path == STDIN_ARG:
        return "<stdin>", sys.stdin.read()
    if not is_python_name(path):  # Java, JS, Rust... parse as junk Python: refuse, exit 2
        print(f"quadfix: not a Python file: {path}", file=sys.stderr)
        return None
    try:
        with open(path, encoding="utf-8") as fh:
            return path, fh.read()
    except (OSError, UnicodeDecodeError) as exc:
        print(f"quadfix: cannot read {path}: {exc}", file=sys.stderr)
        return None


def _rewrite_targets(paths: list[str], out: str | None) -> list[str | None]:
    """OUT itself for one file; for several, OUT/<path relative to their common directory>."""
    if not out or len(paths) == 1:
        return [out] * len(paths)
    absolute = [os.path.abspath(p) for p in paths]
    root = os.path.commonpath([os.path.dirname(p) for p in absolute])
    return [os.path.join(out, os.path.relpath(p, root)) for p in absolute]


def _analyze_files(paths: list[str], opts) -> tuple[list[dict], bool]:
    """(reports, whether any file could not be read), in argument order."""
    # quadfix false positive: reports O(n*paths) for the copy inside the loop, but copy.copy(opts)
    # is a shallow copy of the fixed set of options: O(1) per file.
    reports, unreadable = [], False
    for path, target in zip(paths, _rewrite_targets(paths, opts.rewrite)):
        loaded = _read_source(path)
        if loaded is None:
            unreadable = True
            continue
        file_opts = copy.copy(opts)
        file_opts.rewrite = target
        reports.append(analyze_program(*loaded, file_opts))
    return reports, unreadable


def _write_sarif(out: str, reports: list[dict]) -> bool:
    import json

    try:
        with open(out, "w", encoding="utf-8") as fh:
            json.dump(to_sarif_many(reports), fh, indent=2)
            fh.write("\n")
    except OSError as exc:
        print(f"quadfix: cannot write {out}: {exc}", file=sys.stderr)
        return False
    return True


class OutputFormat(StrEnum):
    """`--format`: the full report, or one linter line per finding."""

    TEXT = "text"
    SHORT = "short"


def _print_reports(reports: list[dict], as_json: bool, many: bool, fmt: OutputFormat) -> None:
    import json

    if not reports:
        return
    if fmt is OutputFormat.SHORT:
        # Every unsuppressed finding, e.g. "prog.py:4: quadfix.hidden-cost `x in out`: ..."
        for finding in blocking_findings(reports, set(FailOn)):
            print(finding)
        return
    if as_json:
        print(json.dumps(reports if many else reports[0], indent=2, default=str))
        return
    for i, report in enumerate(reports):
        if i:
            print()
        print_report(report)


class FailOn(StrEnum):
    """Finding kinds that `--fail-on` turns into exit status 1 (commit blocking)."""

    QUADRATIC = "quadratic"
    HIDDEN_COST = "hidden-cost"


def _fn_findings(path: str, fn: dict, fail_on: set[FailOn]) -> list[tuple[int, str]]:
    # (line, text), e.g. (1, "prog.py:1: quadfix.quadratic `f` is O(n^2)")
    found = []
    if FailOn.QUADRATIC in fail_on and is_quadratic(fn):
        found.append(
            (
                fn["line"],
                f"{path}:{fn['line']}: {RULE_QUADRATIC} `{fn['name']}` is {fn['estimated_bound']}",
            )
        )
    if FailOn.HIDDEN_COST in fail_on:
        found += [
            (h["line"], f"{path}:{h['line']}: {RULE_HIDDEN} `{h['code']}`: {h['why']}")
            for h in fn["hidden_costs"]
        ]
    return found


def blocking_findings(reports: list[dict], fail_on: set[FailOn]) -> list[str]:
    """One `path:line: rule message` per finding of a `fail_on` kind; a function marked
    `# quadfix false positive:` contributes none. Sorted by line within each file."""
    # quadfix false positive: reports O(n^2) for sorted() inside the file loop, but each file sorts
    # only its own findings, so the sorts together cover every finding once: O(F log F).
    found = []
    for report in reports:
        in_file = []
        for fn in report["functions"]:
            if fn.get("suppression") is not None:
                continue
            in_file += _fn_findings(report["file"], fn, fail_on)
        found += [text for _, text in sorted(in_file, key=lambda f: f[0])]
    return found


def _report_blocking(reports: list[dict], fail_on: list[FailOn], fmt: OutputFormat) -> list[str]:
    """Print each --fail-on finding to stderr, unless --format short already printed it
    to stdout; return them."""
    blocking = blocking_findings(reports, set(fail_on))
    if fmt is OutputFormat.SHORT:
        return blocking
    for finding in blocking:
        print(finding, file=sys.stderr)
    return blocking


def _findings_status(reports: list[dict], fail_on: list[FailOn], fmt: OutputFormat) -> int:
    """1 if a rewrite failed re-verification or a --fail-on finding remains, else 0."""
    failed = any(not r["verified"] for report in reports for r in report["rewrites"])
    blocking = _report_blocking(reports, fail_on, fmt)
    return 1 if failed or blocking else 0


def _config_defaults(argv: list[str]) -> dict | None:
    """Defaults from `--config FILE` or the nearest pyproject.toml; None after an error."""
    pre = argparse.ArgumentParser(add_help=False)
    pre.add_argument("--config")
    path = pre.parse_known_args(argv)[0].config or find_pyproject(os.getcwd())
    if path is None:
        return {}

    try:
        defaults = config_defaults(load_table(path))
        defaults["fail_on"] = [FailOn(v) for v in defaults.get("fail_on", [])]
    except (ConfigError, ValueError) as exc:
        print(f"quadfix: {path}: {exc}", file=sys.stderr)
        return None
    return defaults


def _size_list(text):
    """A comma-separated list of positive sizes, or an argparse usage error."""
    try:
        sizes = [int(s) for s in text.split(",")]
    except ValueError:
        sizes = []
    if not sizes or any(n <= 0 for n in sizes):
        raise argparse.ArgumentTypeError(f"expected positive comma-separated sizes, got {text!r}")
    return sizes


def _finish_opts(opts):
    """Parse the size lists and apply implied flags: --rewrite and --prove imply --run."""
    opts.sizes = _size_list(opts.sizes)
    opts.time_sizes = _size_list(opts.time_sizes)
    if opts.budget <= 0:
        raise argparse.ArgumentTypeError(f"--budget must be positive, got {opts.budget}")
    opts.run = opts.run or bool(opts.rewrite) or opts.prove is not None
    if opts.prove is not None:
        require_z3()
    return opts


def run_analyze(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        prog="quadfix analyze",
        description="Analyze any Python program: loop structure and complexity "
        "bounds from tree-sitter, hidden linear work, optimization "
        "hints; with --run also behavioural identification, measured "
        "growth and verified rewrites.",
    )
    parser.add_argument(
        "files",
        nargs="+",
        metavar="FILE",
        help="Python files, globs (quoted, ** recurses), directories (recursive), or - for "
        "stdin; --rewrite then takes a directory",
    )
    parser.add_argument(
        "-f",
        "--function",
        action="append",
        help="only this function (name or Class.method); repeatable",
    )
    parser.add_argument(
        "--run",
        action="store_true",
        help="import the program (runs its top-level code, not "
        "__main__ blocks) and analyze module-level functions "
        "dynamically",
    )
    parser.add_argument(
        "--rewrite",
        metavar="OUT",
        help="write a copy with identified functions replaced by "
        "verified faster versions (implies --run); a directory for several files",
    )
    parser.add_argument(
        "--input-gen",
        metavar="EXPR",
        help="input model for growth: a Python expression for "
        "`lambda n, rng: [args_tuple, ...]` (inputs of size n)",
    )
    parser.add_argument(
        "--sizes", default="50,100,200,400", help="input sizes for growth measurement"
    )
    parser.add_argument(
        "--time-sizes",
        default="500,1000,2000,4000",
        help="larger sizes for wall-clock timing (used only when "
        "line counts may miss work done in C builtins)",
    )
    parser.add_argument(
        "--budget", type=int, default=3_000_000, help="max executed lines per call before aborting"
    )
    parser.add_argument(
        "--prove",
        nargs="?",
        type=int,
        const=5,
        default=None,
        metavar="N",
        help="prove each identified function equivalent to its "
        "replacement (with --rewrite: the rewritten function to "
        "the original) for every integer list of length <= N "
        "(default 5), using Z3; implies --run",
    )
    parser.add_argument(
        "--prove-timeout",
        type=float,
        default=60.0,
        metavar="S",
        help="seconds per proof (default 60); a timeout reports the largest length proved",
    )
    parser.add_argument(
        "--cache",
        action="store_true",
        help="reuse results of earlier runs, keyed by function hash, in "
        ".cache/quadfix/cache.pkl under the current directory; the file is "
        "unpickled, so it is trusted input like the analyzed program",
    )
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--json", action="store_true", help="machine-readable output")
    output.add_argument(
        "--format",
        type=OutputFormat,
        choices=list(OutputFormat),
        default=OutputFormat.TEXT,
        help="text: the full report (default); short: one `path:line: rule message` "
        "line per unsuppressed finding (linter output)",
    )
    parser.add_argument(
        "--sarif",
        metavar="OUT",
        help="also write the findings as a SARIF 2.1.0 log (code scanning)",
    )
    parser.add_argument(
        "--fail-on",
        action="append",
        type=FailOn,
        choices=list(FailOn),
        default=[],
        help="exit 1 if any unsuppressed finding of this kind remains (linter / "
        "pre-commit mode); repeatable",
    )
    parser.add_argument(
        "--config",
        metavar="FILE",
        help="read [tool.quadfix] defaults from FILE instead of the nearest pyproject.toml",
    )
    if any(a in ("-h", "--help") for a in argv):
        # help never depends on a config file being valid
        parser.parse_args(argv)
    defaults = _config_defaults(argv)
    if defaults is None:
        return 2
    parser.set_defaults(**defaults)
    try:
        opts = _finish_opts(parser.parse_args(argv))
    except argparse.ArgumentTypeError as exc:
        parser.error(str(exc))
    expansion = expand_paths(opts.files)
    for pattern in expansion.unmatched:
        print(f"quadfix: no files match {pattern}", file=sys.stderr)
    usage_error = _input_error(expansion.paths, opts.rewrite)
    if usage_error:
        print(f"quadfix: {usage_error}", file=sys.stderr)
        return 2
    with cache_session(opts.cache):
        # user code runs in here; the report is printed after it, on the real stdout
        with stdout_to_stderr() if opts.run else nullcontext():
            reports, unreadable = _analyze_files(expansion.paths, opts)
        many = len(opts.files) > 1 or expansion.paths != opts.files
        if opts.sarif and reports and not _write_sarif(opts.sarif, reports):
            return 2
        _print_reports(reports, opts.json, many, opts.format)
        if unreadable or expansion.unmatched or not reports:
            _report_blocking(reports, opts.fail_on, opts.format)
            return 2
        return _findings_status(reports, opts.fail_on, opts.format)
