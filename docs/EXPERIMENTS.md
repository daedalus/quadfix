# EXPERIMENTS.md — AST experiments and what they settled

One section per experiment: the idea, what was run, the result, and what was
kept. Deliverables are named where they exist.

## 1. Invert the AST

- **Idea.** Take an O(n^2) library function, invert its AST, unparse.
- **Ran.** `dup_pairs`, two readings: literal child-slot reversal, and a
  role-preserving mirror (reverse every list field, swap `left`/`right` and
  `body`/`orelse`, dualize comparisons).
- **Result.** Literal reversal still unparses, to gibberish:
  `def dup_pairs(return False): ...`. The mirror produces empty `if`/`for`
  bodies, so `ast.unparse` emits invalid Python. Even patched, the mirror moves
  `return False` to the top (the function is O(1) dead code) and turns
  `range(i + 1, len(a))` into the always-empty `range(len(a), 1 + i)`.
- **Verdict.** Rejected as a rewrite source. Inversion is only defined for
  homogeneous ordered trees like expressions, and even there it changes values
  (`a - b` becomes `b - a`).

## 2. Leaf-rooted traversals

- **Idea.** Traverse the tree once from every leaf as the root.
- **Ran.** `dup_pairs`: 16 leaves, 31 nodes.
- **Result.** Structural re-rooting is impossible in a typed AST: a leaf has no
  child slots and every non-root node's slots are already saturated. As a
  traversal order, one traversal already visits every node, so the 16 runs emit
  the same fragment multiset in different orders: 496 fragments, 10,464
  characters, 66x the source. The order is bottom-up along the leaf-to-root
  spine and top-down in the subtrees hanging off it. Rebuilding from the
  sequence fails: the first symbol has arity 0 while 30 nodes remain.
- **Verdict.** Rejected. The O(n) form of "a value for every root" is rerooting
  DP, or one Euler tour.

## 3. Semantics-preserving transformations

- **Idea.** Classify which AST edits preserve meaning.
- **Result.** The unconditional set is tiny: alpha-renaming, congruence, pure
  dead-code elimination. Algebraic laws are conditional: float
  non-associativity, `-0.0`, asymmetric `__eq__`, NaN identity in sets,
  `+=` aliasing, `b` evaluated twice when `a < b < c` expands, short-circuit
  returning an operand. Guarantees are bounded-domain checks or subset proofs
  only; equivalence of arbitrary Python is undecidable.
- **Kept.** The "Semantics checklist" section of `docs/LIBRARY_ANATOMY.md`.

## 4. Mutant audit

- **Idea.** Mutate fast impls and see which mutants the spec oracle misses.
- **Ran.** `tools/mutant_audit.py`: one-node mutants at the first eligible
  node, fresh random inputs from the spec's own generator, every call under a
  line budget and wall clock. First three kinds, then six (added off-by-one,
  statement swap, return flip).
- **Result.** Three kinds: 1,150 mutants, 708 witnessed, 625 killed, 44
  escaped, 39 unjudged. Six kinds: 1,920 mutants, 1,098 witnessed, 1,001
  killed, 44 escaped, 53 unjudged. Escaping witnesses sit inside the checked
  range (`goldbach_pairs` at 197, checked up to 300): sparse sampling, not a
  domain violation. Unjudged means the mutant hangs on a case; `verify` has no
  budget, so the tool wraps it in `wall_clock`. An early unbudgeted probe spun
  24 minutes at 100% CPU.
- **Verdict.** Kept as a report tool. A test asserting zero escapes would be
  permanently red.

## 5. Widened cross-impl agreement

- **Idea.** All non-decoy impls of a spec must agree on widened items (str,
  NaN, tuple, frozenset, list).
- **Result.** 66 specs disagree, legitimately: `nearest([-1.0, nan])` is
  `[-1, 0]` from the scan and `[-1, -1]` from the guarded stack; `window` with a
  string `k` raises in one impl and returns `[]` in another. Widening exists to
  compare a target with its rewrite, not impls with each other.
- **Verdict.** Rejected.

## 6. Guard presence

- **Idea.** Every guarded spec has an impl that actually carries a guard.
- **Ran.** `tests/test_library_structure.py`, tokens `type`, `__class__`,
  `isinstance`, `except TypeError`.
- **Result.** Holds. `first_positions_dict` spells its guard
  `map(type, ...) <= {int, str}`, so the token list must stay broad.
- **Verdict.** Kept as a registry drift check.

## 7. Two-parser agreement, round-trip, mechanism matrix

- **Idea.** tree-sitter (the tool) and `ast` (the tests) see the same program;
  the mechanism matrix names exist.
- **Ran.** `tests/test_library_structure.py`.
- **Result.** Function name and parameter list agree for every impl;
  unparse-reparse is the identity; every `SPEC_MECHANISM` key is a spec and
  `mechanism_of` returns its mechanism.
- **Verdict.** Kept.

## 8. Mechanical rewrite fixed point

- **Idea.** Applying a mechanical edit twice must equal applying it once.
- **Ran.** `tests/test_mechanical_edits.py`: apply every edit to the source,
  re-analyze the result.
- **Result.** 6 impls are edited; all reach a fixed point.
- **Verdict.** Kept. A rule that kept matching would oscillate.

## 9. Fragment rename invariance

- **Idea.** Renaming every identifier must not change which statement runs
  `fragments.py` discovers (it finds the output variable by name).
- **Ran.** `tests/test_fragment_rename.py`: all assigned names and parameters
  renamed, line spans compared after normalizing both sides through
  `ast.unparse`.
- **Result.** 0 of 480 impls change.
- **Verdict.** Kept.

## 10. Decoy counterexample minimality

- **Idea.** Each decoy's first failing input should be minimal.
- **Result.** 60 decoys admit a smaller oracle-accepted failing input, but most
  shrinks are out-of-domain: `floyd_break_inf_decoy`'s 3x3 matrix shrinks to a
  single row, which the oracle still accepts. Oracle acceptance is not a domain
  definition.
- **Verdict.** Rejected; nothing asserted.

## 11. Statement splicing

- **Idea.** Splice one statement of a fast impl into the slow impl of the same
  spec, rename parameters, and let the oracle decide.
- **Ran.** `tools/splice_generator.py`: 8 attempts per spec, oracle under
  `wall_clock`, growth measured on accepted hybrids.
- **Result.** 1,792 attempts, 9 unloadable, 147 no-ops, 86 accepted distinct
  hybrids, a few of them `~n` from a `~n^2` parent (e.g. `digit_multiply`,
  `lcs_length`). The count wobbles between runs because some specs are timed.
- **Verdict.** Kept as a report tool.

## 12. The recurring lesson

Three proposed assertions were too strong for a sampled domain (widened
agreement, decoy minimality, mutant escapes). The oracle defines a sampled
domain, so any assertion stronger than its case set is either false or
tautological. And any code that is not trusted, mutants and spliced hybrids
included, must run under `trace_run` / `wall_clock`.
