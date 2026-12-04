# quadfix — Algorithmic Convergence Laboratory

Formerly acl-sair, acl stands for Algorithmic Convergence Laboratory.

`acl.py` finds quadratic code in Python programs, explains why it is quadratic,
and, for problems it recognizes, replaces it with a verified linear version.

It reads program structure with [tree-sitter](https://tree-sitter.github.io/)
and checks behaviour against specifications written from the mathematical
definitions (**SAIR**, semantic representation). It also describes how code runs
(**AIR**, operational representation) and synthesizes replacements with
**CEGIS** (counterexample-guided inductive synthesis).

It is one file, and its only dependencies are tree-sitter and the tree-sitter
Python grammar.

```bash
pip install -r requirements.txt     # tree-sitter, tree-sitter-python
python3 acl.py samples/sample.py    # analyze a program
python3 acl.py demo                 # run the built-in laboratory (~3 s)
```

## Analyzing a program

```bash
python3 acl.py analyze prog.py            # static analysis (also: acl.py prog.py)
cat prog.py | python3 acl.py -            # from stdin
python3 acl.py prog.py --run              # + identify, measure, propose
python3 acl.py prog.py --rewrite fast.py  # + write a patched, re-verified copy
python3 acl.py prog.py -f two_sum         # one function (repeatable)
python3 acl.py prog.py --json             # machine-readable report
```

### Static analysis (default)

Every function, method, nested function, async function, and top-level code that
contains loops gets a report. The analysis needs no imports and works on files
with syntax errors, because tree-sitter recovers and the report says where.

- **Loop structure.** It reports loop nests and their extents, counting
  comprehensions as loops. Extents are `n` for loops over input sequences, or a
  parameter name such as `k`.
- **Amortized loops.** A `while` loop that pops a stack, deque or heap on every
  iteration, where that container is only pushed outside the loop, can run at
  most as many times as there are pushes. It adds nothing to the bound. This is
  why a monotonic stack is `O(n)` even though its loops are nested.
- **Hidden linear work inside loops.** It flags `x in some_list`, `list.pop(0)`,
  `insert`, `index`/`count`/`remove`, `sum`/`max`/`min`/`sorted` over a
  sequence, and slices. Membership on sets and dicts is not flagged.
- **Hints.** Each hint has a line number. Patterns covered: pairwise `i < j`
  scans (a set/dict for equality, a dict of complements for pair-sums),
  backward nearest-smaller scans (a monotonic stack), list membership (a set),
  `pop(0)` (`collections.deque`), and repeated aggregates (a running value,
  prefix sums, or a monotonic deque).

```text
-- previous_lower  (line 7)  params: prices
   loops: 2 (0 amortized)   nested-loop bound: O(n^2)   estimated bound: O(n^2)
   hint: line 12: backward scan for the nearest smaller/greater element -> a monotonic stack makes it O(n) overall

-- unique_in_order  (line 51)  params: xs
   loops: 1 (0 amortized)   nested-loop bound: O(n)   estimated bound: O(n^2)
   hidden cost: line 55: `x not in seen` - membership test on a list scans it
   hint: line 55: `x not in seen` inside a loop -> keep a set alongside (or instead of) the list
```

### `--run`: behaviour, growth, replacements

`--run` imports the file as a module, not as `__main__`, so `if __name__ ==
"__main__"` blocks do not run. Then, for each module-level function:

1. **Identification.** The function runs on the full test set of each built-in
   specification with the same number of arguments. A match means equal output
   on every input, whatever the function is called.
2. **Growth.** It counts executed lines on five adversarial input shapes and fits
   a log-log slope: about 1 is linear, about 2 is quadratic. Every call runs
   under a line budget (`--budget`), so a runaway function is stopped.
   Line counting cannot see work done inside C builtins (`max` over a slice,
   `list.pop(0)`, `in` on a list). When the static estimate is higher than the
   line counts, the function is also timed at larger sizes (`--time-sizes`).
3. **Replacement.** For an identified function: a CEGIS-synthesized program, or
   the best library implementation (for duplicates), with its own bound and
   growth.

Functions that match no specification still get growth measurements. They use a
default input model (a list of ints, plus `k = n/4` for a second argument), or
your own:

```bash
python3 acl.py prog.py --run -f two_sum --input-gen 'lambda n, rng: [(list(range(n)), -1)]'
```

> `--run` executes the file's top-level code. Use it on code you trust.

### `--rewrite OUT`

`--rewrite` writes a copy of the file in which each identified function, where
the replacement is measurably faster, gets the replacement body. The original
signature, annotations, decorators, docstring and indentation are kept. The
replacement's variables are renamed to your parameter names, and missing imports
(`from collections import deque`) are added. The new file is then imported, and
each rewritten function is checked again against its specification and its
growth measured again:

```text
   rewrote skyline_area (histogram, synthesized by CEGIS): verified on 5661 inputs; now ~n (slope 0.99)
```

Exit status: 0 on success, 1 if a rewrite fails re-verification, 2 if the
file cannot be read.

## Built-in problems

| spec | definition | linear replacement |
|---|---|---|
| `nearest` | index of the nearest strictly smaller element to the left, or −1 | monotonic stack (CEGIS) |
| `window` | maximum of every window of size `k` | monotonic deque (CEGIS) |
| `histogram` | largest rectangle under a histogram | stack, resolve on pop (CEGIS) |
| `duplicate` | is there a pair `i < j` with `a[i] == a[j]`? | guarded hash set (library) |

Each specification is checked with a bounded-exhaustive input set plus seeded
random inputs. The `duplicate` inputs include `1 == True`, a shared NaN
object, strings and unhashable lists. The usual rewrite `len(set(a)) != len(a)`
fails on those inputs. The guarded version skips NaN-like values and falls back
to the exact pairwise scan when an element is unhashable.

## The laboratory (`acl.py demo`)

The demo runs the full pipeline on the built-in library and checks its own
results:

1. **SAIR**: specifications and their case counts.
2. **Library**: slow, fast and deliberately wrong (decoy) implementations, checked
   against the specifications. Each decoy is caught with a minimal counterexample.
3. **AIR**: static bounds. For example, `nearest_scan` stays `O(n^2)`,
   `nearest_stack` is `O(n)`, `window_heap` is `O(n log n)`, and `window_scan`
   is `O(n*k)`.
4. **Cost growth**: executed-line slopes (≈1.98 for quadratic, ≈1.00 for linear).
5. **CEGIS**: two sketches with holes (112 candidates per spec). Each
   counterexample is kept, and later candidates are tested against them before
   the verifier runs. It finds every correct filling and reports that duplicate
   detection has no solution in this grammar.
6. **Convergence**: random renaming and comparison flips, edited directly in the
   source over tree-sitter byte ranges. 208 programs reduce to 15 normalized trees
   and 7 behaviours. The synthesized histogram program turns out to equal
   `hist_stack` up to renaming. A wrong program that only collides on the probe
   set is split off again by a counterexample from its specification.
7. **Report**: a verified replacement for every quadratic implementation.
8. **Limits**: what has and has not been established.

```bash
python3 acl.py demo --quick | --show-source | --mutants 25 --seed 7
```

## What is and isn't proven

Established for each accepted replacement:
- equal output to an independent oracle on every input of a bounded-exhaustive
  domain, plus random inputs;
- a static bound from a sufficient amortization rule, matched by measured growth.

Not established:
- **Equivalence for all inputs.** That would need a proof or an SMT/symbolic
  check.
- **General algorithm discovery.** The specifications and the two sketches are
  written by hand; CEGIS fills holes in them but does not invent new skeletons.
- **Exact static bounds.** The static analysis is a heuristic: `while` trip
  counts are assumed to be about `n`, recursion is not modelled, and only
  module-level functions are executed.
- **The guarded duplicate rewrite in every case.** It assumes hash agrees with
  `==`, `==` is reflexive for non-NaN values, and `==` has no side effects.

## Formal models

`formal/` contains TLA+ models of the linear replacements and of the CEGIS loop,
for the TLC model checker, and Lean 4 proofs that `nearest_stack` and
`dup_guarded` match their specifications on all inputs. It also proves the
amortized bound of `nearest_stack` and that CEGIS returns exactly the correct
candidates. See [`formal/README.md`](formal/README.md); these files have not
been machine-checked yet.

## Tests

```bash
python3 -m pytest -q --timeout=15 tests     # needs pytest-timeout for the flag
```

## Repository layout

```
acl.py              the tool and the laboratory (single file)
samples/sample.py   quadratic functions under unrelated names + everyday code
samples/broken.py   a file with a syntax error
tests/test_acl.py   pytest suite
formal/tla/         TLA+ models (TLC)
formal/lean/        Lean 4 proofs (lake build)
prototypes/         the original prototypes, verbatim
```

## History

The first commit holds the prototypes from the design conversation that
started this project, exactly as written. Running them showed defects that
`acl.py` fixes:

- **CEGIS v0.2 accepted the wrong candidate.** It checked a `"counterexample"`
  key the search never set, so it accepted the strict-pop candidate and then
  failed its own exhaustive check.
- **The AIR extractor crashed on the first assignment.** It passed a list to
  `ast.walk`.
- **The discovery engine labelled unrelated code as sliding-window maximum.** It
  matched nearest-smaller and even bubble sort.
- **ACL v0.1 skipped its own experiment.** It defined its oracles and its
  mutation operator but never called them.
- **The pairwise-duplicate rewrite changed behaviour.** `len(set(a)) != len(a)`
  disagrees with the nested loop on a shared NaN and raises on unhashable
  elements.
- **Some reported histogram counts could not be reproduced** (1,990 and 19,900
  comparisons) on any input shape.
