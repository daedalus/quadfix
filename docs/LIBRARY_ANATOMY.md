# LIBRARY_ANATOMY.md — the quadfix pattern library

## What "the library" is

A problem in quadfix is a spec plus a set of reference implementations. The
spec says what the correct result is (from the mathematical definition); the
library holds how slow and fast code shapes compute it, including plausible
wrong rewrites (decoys). Everything else derives from those two files:

| piece | file | role |
|---|---|---|
| `SPECS` | `src/quadfix/specs.py` | the single source of truth. A `Spec(name, arity, description, oracle, exhaustive, random, worst, proof_domain, timed)`. |
| `[[impl]]` entries | `src/quadfix/library.toml` | source strings: slow, fast and decoy implementations of a spec. |
| `SKETCHES` | `src/quadfix/cegis.py` | program skeletons CEGIS fills; only for problems the grammar can express. `tools/sketcher.py IMPL` drafts one from an impl. |
| `PROBES` | `src/quadfix/signatures.py` | behavioural signatures, one probe set per arity. |
| `ProofDomain` | `src/quadfix/specs.py` | the input space `--prove` ranges over (wired in `proof.py`). |
| tensor tables | `U`, `V`, `W` literals in an `[[impl]]` `src` | a block recursion's rank-r decomposition; `tensor.py` checks its Brent equations (tests, demo), `with_decomposition` splices a Z3-found one in. |
| TLA+ models | `formal/tla/<Problem>.tla` | the replacement as a state machine, plus a `<Problem>_decoy.cfg`. |
| rows to update | `README.md`, `CHANGELOG.md`, `formal/README.md` | problem table, decoy list, model table, status claim. |
| hand-derived cases | `tests/test_regression_library.py` (`HAND`) | a `(spec, args, expected)` triple per spec, derived independently of the oracle; `by_hand()` lists the few specs still exempt. |

How the pieces connect: `identify()` matches a user function to a spec by
arity, then verifies it on the spec's exhaustive + random cases. If
identified, `replacement_for(spec)` picks the best non-decoy library impl
(CEGIS first, else the minimum over `(slope, bound_rank, name)` where slope is
line-count growth, or wall-clock growth when `Spec(timed=True)` or the static
bound exceeds the measured lines — work inside C builtins such as
`sum(a[:i+1])` is one line on the clock, O(n) in time). The winner's source is
spliced into the user's function with the parameters renamed to the target's.
`quadfix demo` re-verifies every impl against its spec and every decoy must
fail.

## Hard constraints (each one comes from a real failure)

- **One function per `[[impl]]` `src`.** `load()` and `ts_function()` take
  exactly one function definition. A helper-function surface form (e.g. a
  `find_k` next to the main function) cannot be an impl; keep it in the tests
  as a shape `identify()` must recognize.
- **Impls run in a bare namespace** (`deque`, `heapq` only). Any import goes
  inside the function body.
- **Decoys fail with a minimal counterexample** — a plausible wrong rewrite,
  wrong on the smallest input that exposes it (state the input in a comment).
- **Never report a vacuous proof.** `prove_equivalent` passes the args the
  `ProofDomain` builds; if the domain shape does not fill the function's
  arity, both sides raise the same `TypeError` and an inequality proof
  degenerates to "proved". Give the spec a domain that fills the arity
  (`with_int`, `with_k`, `with_target`, `with_list`, `with_funcs`) and add the
  non-vacuous test (`test_<spec>_proof_reports_unsupported_not_vacuous`).
  Unsupported operations (`range(n)`, hashing) are an honest `unsupported`.
- **A `Spec` with arity > 2 needs `PROBES[arity]`** or `behaviour_signature`
  raises `KeyError` in the demo. Keep the probes spec-independent (local
  callables in `signatures.py`).
- **`Spec(timed=True)` when work hides in C builtins** (slices, `sum`, `in`,
  `pop(0)`): line counts see one line, the clock sees O(n) per step.
- **The ranking winner must be decisive.** `replacement_for` ranks by
  `(slope, bound_rank, name)`; two impls that tie asymptotically under the
  worst model are decided by timing noise or by a static bound that may be
  unsound (a loop bound over `g(k)` is O(n) only if `g` is). Keep only one of
  them as a library impl; test the other as a surface form. The wiring test
  asserts the exact winner, so re-measure after changing the worst model.
- **`worst(n, rng)` defines what "size n" means** for growth measurement;
  it is also the timing input. Make it adversarial for the slow impl's
  weakness.
- **`SPECS` order matters for `identify()`**: candidates are tried in dict
  order, matched by arity first. A spec whose oracle raises on some inputs
  (e.g. ZeroDivisionError) must keep those inputs out of its case sets.

## Semantics checklist (what an "obvious" rewrite gets wrong)

Before trusting a rewrite, or writing a decoy for it, check every equality it
assumes:

- **Floats.** `+` and `*` are not associative (`(a + b) + c != a + (b + c)`),
  and `x + 0` flips `-0.0` to `0.0`.
- **NaN.** `x != x`; a shared NaN object is found in a set by identity, so
  `len(set(a)) != len(a)` misses duplicates of it.
- **Hashability.** Set/dict rewrites raise `TypeError` on unhashable items, and
  `x in set` needs a hash consistent with `==`.
- **`==` is not symmetric** for every class, and container membership tries
  identity before equality.
- **Evaluation order is observable.** Exceptions, side effects, and `b`
  evaluated twice when `a < b < c` becomes `a < b and b < c`.
- **Aliasing.** `x += y` mutates in place where `x = x + y` rebinds; `x + []`
  returns a copy.
- **Mutation during iteration.** Indexing a sequence you mutate is not the
  same as iterating it.
- **Short-circuit.** `a and b` returns an operand, not a bool; De Morgan needs
  `bool` operands.

## Checklist for adding a problem (test-first; AGENTS.md "Workflow: add a problem")

1. Write the tests first: `tests/test_<problem>.py` — the oracle control
   (Rule 19), library passes / decoys fail, oracle values by hand (Rule 27),
   edge cases (Rule 29: empty, length 1, negatives, `1 == True`, bool args),
   decoy counterexamples, growth (`measure_growth` for the fast, `time_growth`
   for the timed slow one), a wiring test asserting the replacement origin and
   re-running the rewritten file, and surface forms `identify()` must recognize.
   Add the non-vacuous proof test to `tests/test_prove.py`.
2. `specs.py`: the oracle from the definition, input families, the `Spec`
   entry (append at the end of `SPECS`), and a `HAND` row in
   `tests/test_regression_library.py`.
3. `library.toml`: a `# ---- <problem> ----` section at the end — slow, fast,
   decoy `[[impl]]`s, each with a one-to-two-line comment above it.
   A decoy whose defect needs a newer interpreter takes `min_python = "3.12"`:
   older ones do not load it. A fast impl the timings can't tell apart from a
   slow one (its cost hides in C) takes `prefer = true`: it wins ranking ties.
   Then run `python tools/similarity_index.py` (probe-order index; a test fails
   on a stale one).
4. `signatures.py`: a `PROBES[arity]` set if the arity is new.
5. `proof.py`: a `ProofDomain` flag (and its wiring) if the args are a new
   shape.
6. `formal/tla/<Problem>.tla` + `<Problem>.cfg` + `<Problem>_decoy.cfg`; run
   TLC on both (model passes, decoy violates). Never commit `tla2tools.jar`,
   `states/` or `*_TTrace_*` files; update the cfg count and the state/time
   ranges in the status claim of `formal/README.md`.
7. `README.md` problem row + decoy bullet, `CHANGELOG.md` entry,
   `formal/README.md` table row, commands and bounds note.
8. `python -m pytest -q --timeout=60 tests` green, `ruff format .` +
   `ruff check .`, `python -m quadfix demo` ends with
   "All self-checks passed."
