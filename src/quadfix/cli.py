"""
quadfix - find quadratic code in Python programs and propose verified linear replacements

One self-contained module that runs the whole pipeline. All program structure is
read with tree-sitter (the Python grammar); Python's compiler is used only to run
programs. Requires:  pip install tree-sitter tree-sitter-python

  1. SAIR   - semantic specifications: each problem is defined by an oracle written
              straight from its mathematical definition, never by a "brute" impl.
  2. Library- reference implementations as *source strings* (quadratic, n log n,
              linear, plus deliberate decoys), verified against the oracles.
  3. AIR    - operational structure from the tree-sitter parse tree: loop nests, extents, containers,
              and a sound-ish amortization rule ("popped every iteration, pushed
              only outside the loop" => the loop costs at most the total pushes).
  4. Cost   - growth measured by counting executed source lines (sys.settrace) on
              adversarial input shapes; log-log slope ~1 => linear, ~2 => quadratic.
  5. CEGIS  - counterexample-guided synthesis over two program sketches with holes.
              Every counterexample the verifier finds is kept, and later candidates
              are rejected against that set *before* the expensive verifier runs.
  6. Convergence - mutate every program (alpha-renaming, comparison flips) with
              byte-range rewrites over the tree-sitter tree, and count distinct
              programs at three levels: raw tree, normalized tree, behaviour.
              Behaviour groups are then re-checked against the specs, so programs
              that merely collide on the probe set are split by a counterexample.
  7. Report - for every quadratic implementation: a verified faster replacement
              (library or synthesized), with measured growth and the static bound.

What this does NOT prove (also printed at the end): bounded-exhaustive + random
testing is evidence, not a proof of equivalence; the specs and the two sketches are
hand-written; synthesis fills holes, it does not invent skeletons.

Standalone tool - analyze ANY Python program:
    python -m quadfix analyze prog.py           # static: every function, method,
                                             # nested function and top-level loop
    python -m quadfix prog.py                   # same (shorthand)
    cat prog.py | python -m quadfix -           # from stdin
    python -m quadfix prog.py --run             # + import it, identify known problems
                                             #   by behaviour, measure growth
    python -m quadfix prog.py --rewrite fast.py # + write a copy with identified
                                             #   functions replaced and re-verified
    python -m quadfix prog.py --run -f two_sum --input-gen \
        'lambda n, rng: [(list(range(n)), -1)]'   # custom input model
    python -m quadfix prog.py --json            # machine-readable report
    python -m quadfix prog.py --run --cache     # + reuse results of earlier runs
                                             #   (keyed by function hash)
    python -m quadfix "src/**/*.py" pkg/ --json # globs and directories expand here, so a
                                             # quoted pattern works without shell globbing;
                                             # --rewrite then takes a directory
    python -m quadfix prog.py --rewrite fast.py --prove [N]
                                             # + Z3 proof that each rewritten
                                             #   function equals the original for
                                             #   EVERY integer list of length <= N
    python -m quadfix prove prog.py f g -n 6    # prove any two functions equivalent

  Static analysis (tree-sitter, works on files with syntax errors): loop nest
  and extents (comprehensions included), amortized stack/deque/heap loops,
  hidden linear work inside loops (`x in some_list`, list.pop(0), insert,
  index/count/remove, sum/max/min/sorted over a sequence, slices), pairwise
  i<j scans, backward nearest-smaller scans, and a fix for each.
  --run imports the file under __name__ != "__main__" (its top-level code does
  run - use it on code you trust) and executes module-level functions under a
  line budget and a 20 s wall-clock backstop (a stopped call is "unknown"). When the static bound exceeds the line counts (work done in C
  builtins), it also times the function at larger sizes.
  --prove (optional, pip install z3-solver) runs the unmodified functions on
  Z3-backed integers and explores every branch: a bounded proof over all
  integer values, or the shortest counterexample. Rewrites that fail it are
  withheld. Code needing concrete values (hashing, value indexing, //, %) is
  reported as not provable, never as proved.

Laboratory experiment:
    python -m quadfix demo                 # full run (~3 min); also `python -m quadfix`
    python -m quadfix demo --quick         # smaller cost sizes and fewer mutants
    python -m quadfix demo --show-source   # also print synthesized programs in full
    python -m quadfix demo --mutants 25 --seed 7

Exit status: demo - 0 only if every self-check passes; analyze - 0 unless a
rewrite fails re-verification or a --fail-on finding remains (1) or the file
cannot be read (2); prove - 0 proved, 1 counterexample, 2 usage error, 3
inconclusive.
"""

from __future__ import annotations

import sys

from .analysis import run_analyze
from .demo import run_demo
from .proof import run_prove

USAGE = """usage:
  quadfix analyze FILE... [--run] [--rewrite OUT] [--prove [N]] [-f NAME] [--json | --format short] ...
  quadfix FILE...             (shorthand for analyze)
  quadfix prove FILE... F G [-n N] [--nonneg] [--cache]   (Z3 bounded equivalence proof)
  FILE is a file, a glob ("src/**/*.py", quote it), a directory, or - (analyze only).
  quadfix demo [--quick] [--mutants N] [--seed S] [--show-source]
  quadfix                     (same as demo)
Run `quadfix analyze -h` or `quadfix demo -h` for all options."""


def main(argv: list[str] | None = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] in ("-h", "--help", "help"):
        print(__doc__)
        print(USAGE)
        return 0
    if not argv or argv[0] == "demo":
        return run_demo(argv[1:])
    if argv[0] == "analyze":
        return run_analyze(argv[1:])
    if argv[0] == "prove":
        return run_prove(argv[1:])
    if argv[0] == "-" or argv[0].endswith(".py") or not argv[0].startswith("-"):
        return run_analyze(argv)
    return run_demo(argv)


if __name__ == "__main__":
    sys.exit(main())
