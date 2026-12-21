"""The self-contained laboratory experiment."""

from __future__ import annotations

import argparse
import random
import sys
from collections import defaultdict

from .air import extract_air, mutate, normalized_hash, raw_hash, render, ts_parse
from .cegis import SKETCHES, cegis
from .common import (
    COMPENSATED_SUM_SINCE,
    COUNTEREXAMPLES,
    FAILURES,
    check,
    counterexamples_for,
    record_counterexample,
    run_safe,
    section,
    table,
)
from .growth import Growth, bound_rank, measure_growth
from .library import LIBRARY_SOURCES, Impl
from .signatures import behaviour_signature
from .specs import NAN, SPECS, oracle_duplicate
from .tensor import (
    Status,
    block_tensor,
    flattening_rank,
    holds,
    impl_decomposition,
    synthesize,
)

# ============================================================================
# Main experiment
# ============================================================================


def holes_str(holes: dict) -> str:
    return ", ".join(f"{k}={v}" for k, v in holes.items())


def tensor_report(library: list[Impl]) -> None:
    """Every library table (U, V, W) against the Brent equations of its block
    product: non-decoys hold, decoys fail. Then Z3 re-derives a scheme at each
    non-decoy's rank: matmul_strassen's 7 for the 2 x 2 product."""
    print("\n  Tensor decompositions (Brent equations of the block product):")
    for impl in library:
        d = impl_decomposition(impl.src)
        if d is None:
            continue
        target = block_tensor(d)
        if target is None:
            continue
        ok = holds(target, d)
        print(f"    {impl.name}: rank {d.rank}, {'holds' if ok else 'FAILS'}")
        check(
            ok != impl.decoy,
            f"{impl.name}: Brent equations should {'fail' if impl.decoy else 'hold'}",
        )
        if impl.decoy:
            continue

        # rank equal to the bound is optimal over Q; above it the gap is open
        bound = flattening_rank(target)
        gap = "optimal" if bound == d.rank else f"gap {d.rank - bound}"
        print(f"    flattening lower bound {bound}: {gap}")
        found = synthesize(target, d.rank)
        print(f"    Z3 at rank {d.rank} over {{-1, 0, 1}}: {found.status.value}")
        # a timeout or a missing z3 is no failure; "none exists" would contradict the table
        refuted = found.status in (Status.UNSAT, Status.BELOW_BOUND)
        check(not refuted, f"Z3 should not refute rank {d.rank}")


def run_demo(argv: list[str]) -> int:
    # quadfix false positive: reports O(n^3) for the nested loops, but the demo takes no program as
    # input: every loop runs over the fixed SPECS, LIBRARY_SOURCES and SKETCHES registries and fixed
    # mutant counts.
    parser = argparse.ArgumentParser(
        prog="quadfix demo", description="Run the built-in laboratory experiment."
    )
    parser.add_argument("--quick", action="store_true", help="smaller run")
    parser.add_argument(
        "--mutants", type=int, default=None, help="mutants per program (default 12, quick 5)"
    )
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument(
        "--show-source", action="store_true", help="print every synthesized solution in full"
    )
    args = parser.parse_args(argv)
    # FAILURES is process-global: an earlier run's failure must not fail this one
    FAILURES.clear()
    sizes = [32, 64, 128] if args.quick else [50, 100, 200, 400]
    n_mutants = args.mutants if args.mutants is not None else (5 if args.quick else 12)
    rng = random.Random(args.seed)

    # ------------------------------------------------------------------ 1
    section("1. SAIR - specifications (oracles written from the definitions)")
    rows = []
    for spec in SPECS.values():
        ex, rd = spec.cases()
        rows.append([spec.name, spec.arity, len(ex), len(rd), spec.description])
    table(["spec", "arity", "exhaustive", "random", "definition"], rows)

    # ------------------------------------------------------------------ 2
    section("2. Library verified against the oracles")
    library = [Impl(name, spec, decoy, src) for name, spec, decoy, src in LIBRARY_SOURCES]
    rows = []
    verdicts = {}  # name -> counterexample, reused by section 6
    for impl in library:
        cex, checked = SPECS[impl.spec].verify(impl.fn)
        verdicts[impl.name] = cex
        verdict = f"PASS ({checked} inputs)" if cex is None else f"FAIL: {cex}"
        rows.append([impl.name, impl.spec, "decoy" if impl.decoy else "", verdict])
        if impl.decoy:
            check(cex is not None, f"decoy {impl.name} should fail its spec")
        else:
            check(cex is None, f"{impl.name} should pass its spec")
    table(["implementation", "spec", "", "result"], rows)

    # The original rewrite's two separate failure modes, shown explicitly:
    # the unchecked set rewrite (a decoy that disagrees with the definition)
    # against the guarded set rewrite (agrees, still set-based). Selected by
    # behaviour, so a rename cannot break this and a broken one cannot hide.
    dup_cases = ([NAN, NAN], [[0], [1]], [1, True])

    def agrees(impl):
        return all(run_safe(impl.fn, (c,))[1] == oracle_duplicate(c) for c in dup_cases)

    dup = [i for i in library if i.spec == "duplicate"]
    decoy = next(i for i in dup if i.decoy and not agrees(i)).fn
    guarded = next(i for i in dup if not i.decoy and "set()" in i.src and agrees(i)).fn
    print("\n  len(set(a)) != len(a) vs the pairwise definition:")
    for case in dup_cases:
        print(
            f"    {case!r:16} definition={oracle_duplicate(case)!r:5} "
            f"set-rewrite={run_safe(decoy, (case,))[1]!r:11} "
            f"guarded={run_safe(guarded, (case,))[1]!r}"
        )

    # The counterexample store: every decoy's minimal failure is recorded,
    # and the verified implementations must replay them cleanly (known-bad
    # inputs are checked before any fresh case is generated).
    for impl in library:
        cex = verdicts[impl.name]
        if impl.decoy and cex is not None and not cex.note:
            record_counterexample(impl.spec, cex.args, cex.expected, f"decoy {impl.name}")
    for impl in library:
        if impl.decoy:
            continue
        for bad_args, expected in counterexamples_for(impl.spec):
            check(
                run_safe(impl.fn, bad_args) == ("ok", expected),
                f"{impl.name} must pass the recorded counterexample {bad_args!r}",
            )
    print(f"  counterexample store: {len(COUNTEREXAMPLES)} recorded, replayed clean")

    # ------------------------------------------------------------------ 3
    section("3. AIR - static structure and bounds (tree-sitter)")
    from importlib.metadata import version

    print(
        f"  parser: tree-sitter {version('tree-sitter')}, "
        f"tree-sitter-python {version('tree-sitter-python')}"
    )
    for impl in library:
        check(
            render(impl.src.encode(), ts_parse(impl.src).root_node, {}, lambda _n: False)
            == impl.src,
            f"identity rewrite must reproduce {impl.name} byte for byte",
        )
    airs = {impl.name: extract_air(impl.src) for impl in library}
    rows = []
    for impl in library:
        air = airs[impl.name]
        rows.append(
            [
                impl.name,
                air.naive_bound,
                air.bound,
                len([l for l in air.loops if l["amortized"]]),
                normalized_hash(impl.src),
            ]
        )
    table(
        [
            "implementation",
            "nested-loop bound",
            "amortized bound",
            "amortized loops",
            "normalized tree",
        ],
        rows,
    )
    print("\n  Amortization evidence:")
    for impl in library:
        for reason in airs[impl.name].evidence:
            print(f"    {impl.name}: {reason}")
    print("\n  Caveats the extractor attaches:")
    for impl in library:
        if airs[impl.name].uncertainties:
            print(f"    {impl.name}: {'; '.join(airs[impl.name].uncertainties)}")
    check(airs["nearest_scan"].bound == "O(n^2)", "nearest_scan should stay O(n^2)")
    check(airs["nearest_stack"].bound == "O(n)", "nearest_stack should be O(n)")
    check(airs["window_deque"].bound == "O(n)", "window_deque should be O(n)")
    check(airs["window_heap"].bound == "O(n log n)", "window_heap should be O(n log n)")
    check(airs["window_scan"].bound == "O(n*k)", "window_scan should be O(n*k)")
    check(airs["hist_stack"].bound == "O(n)", "hist_stack should be O(n)")

    # ------------------------------------------------------------------ 4
    section(f"4. Cost growth - executed lines, worst of 5 input shapes, n = {sizes}")
    growth: dict[str, Growth] = {}
    rows = []
    for impl in library:
        g = measure_growth(impl.fn, SPECS[impl.spec], sizes)
        growth[impl.name] = g
        rows.append(
            [
                impl.name,
                " ".join(str(c) for c in g.costs),
                f"{g.slope:.2f}",
                g.label,
                airs[impl.name].bound,
            ]
        )
    table(["implementation", "line counts", "slope", "measured", "static"], rows)
    print(
        "  (window inputs use k = n/4, so O(n*k) appears as ~n^2; heapq and other "
        "C builtins count as one line)"
    )
    for name in ("nearest_scan", "window_scan", "hist_intervals", "dup_pairs"):
        check(growth[name].label == "~n^2", f"{name} should measure ~n^2")
    for name in ("nearest_stack", "window_deque", "hist_stack", "dup_guarded"):
        check(growth[name].label == "~n", f"{name} should measure ~n")

    # ------------------------------------------------------------------ 5
    section("5. CEGIS - synthesis from the specification over program sketches")
    space = sum(s.size() for s in SKETCHES)
    print(f"  Sketches: {', '.join(s.name for s in SKETCHES)}  ({space} candidates per spec)")
    synthesized: dict[str, Impl] = {}
    synth_growth: dict[str, Growth] = {}
    for spec in SPECS.values():
        result = cegis(spec, SKETCHES)
        print(f"\n  -- {spec.name}")
        for key in (
            "candidates",
            "pruned by type (arity)",
            "pruned by known counterexamples",
            "verifier calls",
            "counterexamples learned",
            "solutions",
        ):
            print(f"     {key:34} {result.stats[key]}")
        print("     counterexamples, in the order they were learned:")
        for sketch, holes, cex in result.trace[:8]:
            print(f"       [{sketch}: {holes_str(holes)}]")
            print(f"         {cex}")
        if len(result.trace) > 8:
            print(f"       ... {len(result.trace) - 8} more")
        if not result.solutions:
            print("     NO SOLUTION in these sketches (the grammar cannot express it).")
            continue
        print("     solutions (all verified):")
        for sol in result.solutions:
            print(f"       [{sol.sketch}: {holes_str(sol.holes)}]  ({sol.checked} inputs)")
        best = result.solutions[0]
        impl = Impl(
            f"synth_{spec.name}",
            spec.name,
            False,
            best.src,
            origin=f"synth_{spec.name}",
            fn=best.fn,
        )
        synthesized[spec.name] = impl
        air = extract_air(best.src)
        g = measure_growth(best.fn, spec, sizes)
        synth_growth[spec.name] = g
        print(
            f"     chosen: {holes_str(best.holes)} -> static {air.bound}, measured "
            f"{g.label} (slope {g.slope:.2f})"
        )
        if args.show_source or spec.name == "nearest":
            print("     source:")
            for line in best.src.rstrip().splitlines():
                print("       | " + line)
    # a lower bound (rule 26): adding a solvable spec or a sketch must not break
    # the demo; losing one of these is a regression
    expected_synth = {
        # the frontier/resolve pair since the beginning
        "nearest",
        "window",
        "histogram",
        "sliding_window_min",
        "prefix_max",
        "prefix_min",
        # the running, best and index families (tools/cegis_bench.py)
        "suffix_max",
        "max_profit",
        "max_subarray_ninf",
        "pair_count_diff",
        # the two-pointer, bitset-state and merge-scan families
        "container_water",
        "subset_sum",
        "merge_two_sorted_lists",
        # the hoist family
        "centered",
        "normalized",
        "min_shifted",
        "max_scaled",
        # the set_filter family
        "unique",
        "filter_in",
        "filter_notin",
        "unique_intersection",
        # the best_minmax family (guarded: the library form stays the replacement)
        "max_product",
        # the prefix_dict family (guarded: the library forms stay the replacements)
        "subarray_sum_k",
        "subarray_xor_k",
        # the frontier_rtl family
        "next_greater_element",
        "daily_temperatures",
        # the divisor_sieve family
        "aliquot_sums_upto",
        "divisor_counts_upto",
        "divisor_square_sums_upto",
        # the count_map family
        "distinct_in_windows",
        # the set_all family
        "subset_check",
        # the elimination family (guarded: the library forms stay the replacements)
        "determinant",
        "linear_solve",
        "tridiagonal_solve",
        "banded_solve",
    }
    # sum() is a plain running total before 3.12, so the running sketch is exact
    if sys.version_info < COMPENSATED_SUM_SINCE:
        expected_synth.add("prefix_sums")
    missing = sorted(expected_synth - set(synthesized))
    check(
        not missing,
        f"CEGIS should still solve the specs the sketches were measured to cover "
        f"(tools/cegis_bench.py); missing: {missing}",
    )
    tensor_report(library)

    # ------------------------------------------------------------------ 6
    section(f"6. Semantic convergence under mutation ({n_mutants} mutants per program)")
    pool: list[Impl] = list(library) + list(synthesized.values())
    mutants: list[Impl] = []
    sig: dict[str, str] = {}  # each program's signature, computed once
    for base in pool:
        base_sig = sig[base.name] = behaviour_signature(base.fn)
        for m in range(n_mutants):
            src = mutate(base.src, rng)
            mutant = Impl(f"{base.name}~{m}", base.spec, base.decoy, src, origin=base.name)
            sig[mutant.name] = behaviour_signature(mutant.fn)
            check(
                sig[mutant.name] == base_sig,
                f"mutation changed behaviour of {base.name}: {src}",
            )
            mutants.append(mutant)
    everything = pool + mutants
    levels = [
        ("programs", len(everything)),
        ("distinct raw trees", len({raw_hash(p.src) for p in everything})),
        ("distinct normalized trees", len({normalized_hash(p.src) for p in everything})),
        ("distinct behaviours on the probe set", len(set(sig.values()))),
    ]
    table(["level", "count"], [[k, v] for k, v in levels])
    norm = {p.name: normalized_hash(p.src) for p in everything}
    check(
        all(norm[m.name] == norm[m.origin] for m in mutants),
        "normalization should undo every mutation",
    )
    by_norm = defaultdict(list)
    for p in pool:
        by_norm[norm[p.name]].append(p.name)
    for names in by_norm.values():
        if len(names) > 1:
            print(f"  Same program up to renaming/orientation: {' == '.join(names)}")

    print("\n  Behaviour groups (formed without looking at the specs), then checked against them:")
    groups: dict[str, list[Impl]] = defaultdict(list)
    for p in everything:
        groups[sig[p.name]].append(p)
    all_growth = dict(growth)
    all_growth.update({f"synth_{k}": v for k, v in synth_growth.items()})
    rows = []
    for s, members in sorted(groups.items(), key=lambda kv: kv[1][0].spec):
        origins = sorted({m.origin for m in members})
        verified, split = [], []
        for origin in origins:
            rep = next(m for m in members if m.origin == origin)
            if rep.name in verdicts:
                cex = verdicts[rep.name]
            else:
                cex, _ = SPECS[rep.spec].verify(rep.fn)
            (verified if cex is None else split).append((origin, cex))
        classes = sorted({all_growth[o].label for o in origins if o in all_growth})
        rows.append(
            [
                s,
                members[0].spec,
                len(members),
                ", ".join(o for o, _ in verified) or "-",
                ", ".join(o for o, _ in split) or "-",
                " / ".join(classes),
            ]
        )
        for origin, cex in split:
            if verified:
                print(
                    f"    probe group {s} MERGED {origin} with "
                    f"{', '.join(o for o, _ in verified)}; the spec splits it: {cex}"
                )
    table(["probe sig", "spec", "size", "verified members", "split off", "growth classes"], rows)

    # ------------------------------------------------------------------ 7
    section("7. Optimization report")
    static = {name: air.bound for name, air in airs.items()}
    static.update({s.name: extract_air(s.src).bound for s in synthesized.values()})
    rows = []
    for impl in library:
        if impl.decoy or all_growth[impl.name].label == "~n":
            continue
        # same spec only: a probe group spans specs, and another spec's impl is
        # not a replacement for this one
        group = [m for m in groups[sig[impl.name]] if m.spec == impl.spec]
        candidates = sorted(
            {m.origin for m in group if not m.decoy and m.origin != impl.name},
            key=lambda o: (bound_rank(static[o]), all_growth[o].slope),
        )
        best_lib = next((o for o in candidates if not o.startswith("synth_")), "-")
        synth = synthesized.get(impl.spec)
        rows.append(
            [
                impl.name,
                f"{all_growth[impl.name].label} ({all_growth[impl.name].slope:.2f})",
                f"{best_lib} ({all_growth[best_lib].slope:.2f})" if best_lib != "-" else "-",
                f"{synth.name} ({synth_growth[impl.spec].slope:.2f})"
                if synth
                else "none in grammar",
            ]
        )
    table(
        ["quadratic implementation", "measured", "library replacement", "synthesized replacement"],
        rows,
    )

    # ------------------------------------------------------------------ 8
    section("8. What has and has not been established")
    print("""  Established for each accepted replacement:
    - output equality with an independent oracle on every input of a bounded
      exhaustive domain plus seeded random inputs (counts shown above);
    - a static bound from a sufficient amortization rule, matched by the measured
      line-count growth on five adversarial input shapes.
  Not established:
    - equivalence for all inputs (that needs a proof or an SMT/symbolic check;
      the frontier invariants are the standard textbook arguments);
    - the specs and the sketches are written by hand: CEGIS fills holes in two
      skeletons and finds every correct filling; it does not invent skeletons;
    - the guarded hash rewrites hold only if hash agrees with ==, == is
      reflexive for non-NaN values and == has no side effects;
    - specs compare return values, not mutations of the arguments;""")
    unsolved = [name for name in SPECS if name not in synthesized]
    print(f"    - no solution in this grammar: {', '.join(unsolved)}")

    section("Result")
    if FAILURES:
        print(f"  {len(FAILURES)} self-check(s) FAILED:")
        for f in FAILURES:
            print("   - " + f)
        return 1
    print("  All self-checks passed.")
    return 0
