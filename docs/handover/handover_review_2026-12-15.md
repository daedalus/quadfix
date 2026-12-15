# Handover: full-codebase review (2026-12-15)

Four parallel read-only reviews covered the whole repo against `AGENTS.md`:
core engine (`analysis`, `cegis`, `proof`, `growth`, `signatures`, `mechanisms`, `fragments`, `mechanical`, `common`),
parser/specs/library (`air`, `specs`, `library.toml`, `targets`, `sarif`, `config`),
tests/CLI/demo/acl/tools/CI, and `formal/` + docs.

Baseline observed on this machine:
`PYTHONPATH=src python3 -m pytest -q tests` → **6812 passed, 2 failed** (both environment-sensitive, see below);
`ruff check .` and `ruff format --check .` clean; 210 specs, 746 `[[impl]]`s, every decoy still fails, every impl still passes;
all 210 case sets build and no constant function passes any oracle; Lean has no `sorry` and only `propext`/`Quot.sound`.

The two failing tests are `test_matrix_multiply.py::test_zip_form_is_not_slower[6]` (timing assertion, red under the
default coverage addopts; passes 30/30 with `--no-cov`) and `test_z3_optional.py::test_regression_z3_tests_skip_without_z3`
(replaces `PYTHONPATH` instead of extending it, so it only passes when the package is installed).

## Fix first (soundness)

| # | Where | Problem |
|---|-------|---------|
| 1 | `proof.py:78-88` | A Z3 `unknown` branch is treated as infeasible and dropped, so `prove_equivalent` can report `proved` for a pair that differs (reproduced with an `rlimit`-bounded Pell check). Only `unsat` may prune. Rule 15. |
| 2 | `proof.py:511` + CLI `-n` | `max_n = -1` yields `status == "proved"` with zero paths and "EQUIVALENT for no length". Reject `max_n < 0`; never set proved when `proved_up_to < 0`. |
| 3 | `specs.py:3804, 3887, 3911, 3932, 3973, 4093` | Six arity-2 specs (`merge_two_sorted_lists`, `levenshtein`, `levenshtein_coarse`, `hamming_distance`, `levenshtein_similarity`, `subtree_shapes`) have no `ProofDomain`, so `args()` builds one argument, both sides raise `TypeError`, and the proof is vacuous. Reproduced: a wrong `a+b` is "proved" equivalent to `sorted(a+b)`. |
| 4 | `proof.py:564` | `quadfix prove` loads the target without a budget; top-level code runs unguarded. `sys.exit(0)` at top level exits 0 (looks like proved), a raise exits 1 (documented as counterexample), `while True` hangs 20 s then crashes. Rule 18. |
| 5 | `formal/tla/Tchoukaillon.tla:37,39-43`, `Tchoukaillon_decoy.cfg:7` | The model does not parse (`SUM(j \in ... : ...)` is not TLA+), `Prefix` computes suffix sums, and the decoy cfg does not check `FinalCorrect`, so it cannot fail. `formal/README.md` and `README.md` claim it passes. Rule 20. |

## Other bugs

| Where | Problem |
|-------|---------|
| `air.py:1477-1503` | `_amortize` does not track refills via `extend`/`+=`, so an exponential while is reported `O(n)` with false evidence. |
| `air.py:1156-1173` | An annotation or unknown assignment turns a container kind into `mixed`/drops it, hiding a real quadratic membership scan. |
| `common.py:124-141` | `copy_args` is shallow past two levels (tuples, dicts, deeper lists); mutating targets corrupt shared cached cases. |
| `targets.py:275-282` | `load_target` prepends the target dir to `sys.path` at position 0 and never restores it; target modules stay in `sys.modules`. |
| `mechanical.py:179` | A `for q in a:` rebinding is treated as queue-safe; the wrong container is rewritten (caught by verification, wasted). |
| `analysis.py:324-331` | `ensure_imports` counts function-local imports as module-level, so a needed import is not added. |
| `signatures.py:57` | `behaviour_signature` raises `KeyError` for arity 0 or >4 (public API). |
| `growth.py:49` | `fit_slope` divides by zero on one/repeated sizes; `--sizes 50,50,50` crashes with a traceback. |
| `growth.py:52-58` | `bound_rank` ties `O(log n)` with `O(1)` and `O(n*k)` with `O(n^2)`; can pick the quadratic impl. |
| `growth.py:92` | `"between n and n^2"` maps to degree 1 (under-states). |
| `analysis.py:1427-1428, 1484-1486` | `--sizes`, `--time-sizes`, `--budget`, `--input-gen` are unvalidated; tracebacks instead of exit 2. Config path validates the same values. |
| `analysis.py:1274-1282` | `UnicodeDecodeError` is not caught: a latin-1 source file crashes with a traceback. |
| `analysis.py:1535-1538` | `analyze -h` fails when the cwd config is invalid (config loaded before parsing). |
| `demo.py:344-348` | The "library replacement" column can name an impl of a different spec (signature groups span specs). |
| `demo.py:384-388` + `common.py:13` | `FAILURES` is never cleared at the start of `run_demo`; a passing run can report an earlier failure. |
| `specs.py:4942` | `a352881.worst` ignores `n`, so growth measurement for it is vacuous. |
| `specs.py:974-979, 1045-1050` | `oracle_minimax`/`oracle_expectiminimax` only treat `int` as a leaf; float leaves raise (latent, reached by widened cases). |
| `sarif.py:43` | A line 0 is silently clamped to 1. |

## Tests and CI

- Exit codes 1 (analyze, withheld rewrite) and 3 (prove, unsupported) are never asserted (rule 17).
- Tests that pass when the code is wrong: `test_integration.py:71` (`in (0, 1)`), `test_pipeline.py:142`, `test_counterexamples.py:58-77`, `test_rewrite.py:76,79-97`, `test_cegis_bench.py:31`, `test_sketches.py:44-53` (one direction only).
- Equivalence from the code under test on both sides (rule 27): `test_matrix_multiply.py:132,139`, `test_transitive_closure.py:172`, `test_branch_and_bound.py:47-54`.
- No cleanup (rule 28): `COUNTEREXAMPLES` leaks across `test_counterexamples.py`; `sys.modules`/`sys.path` leak from every `--run` test.
- Order/count coupling (rule 26): `demo.py:238-261` pins the exact CEGIS spec set; `test_acl.py:63`, `test_core.py:116` assume library order.
- `test_regression_library.HAND` covers 194 of 210 specs; `docs/LIBRARY_ANATOMY.md:19` claims one row per spec.
- Baselines are byte-sorted but CI sorts with the runner locale (`ci.yml:86-91,119-122`): use `LC_ALL=C sort`.
- Stale ratchet entries: `lizard-baseline` `_hints`, `mypy-baseline` `analysis.py` append entry, `ruff.toml:28` `SIM105`.
- `ruff.toml:2` targets py310 while `requires-python = ">=3.11"`.
- Actions are tag-pinned, not SHA-pinned; PyPI publish mixes OIDC with a token.
- `tools/release.sh:12,24` + `bumpversion.cfg`: wrong config filename (`.bumpversion.cfg` vs `bumpversion.cfg`), hardcoded `0.1.0 -> 0.2.0` replacement, and a clean-tree check that ignores staged/untracked files.
- `tools/tree_pipeline/selfcheck.py:139-140` NaN check can never fire; `:52-55` checks only the first 50 rows.
- `pyproject.toml` test extra installs `hypothesis`, `pytest-mock`, `pytest-asyncio`; none are used.

## Facade, style, perf

- `acl.py` does not re-export `config`, `mechanical`, `mechanisms`, `paths`, `sarif` despite claiming "the whole public API".
- `analyze_program` (`analysis.py:602-765`) is 152 NLOC / CCN 50; `print_report` is 97/34. Split per stage.
- `sarif.py:99-101` `to_sarif` is dead; `sarif.py:74-75` suppression branch is unreachable.
- `mechanisms.CONFIDENCE_MIN_SHARE` is unused; `pattern_confidence` hardcodes the rule.
- `_sequence_params` is an arrow anti-pattern; stale corpus counts in `air.py:1700-1704` and `analysis.py:692`.
- `library.toml` is parsed twice at import (`library.py:64-65`); a bad `min_python` raises a bare `ValueError`.
- Perf: `_dead_after` rescans per while loop (`air.py:546-582`); O(H×A) aggregate match in `_hints`; O(k²) list membership in `function_locals` and `oriented_order`.
- Memory: `Spec.cases()` caches ~513k cases (~205 MB) for a full sweep.

## Formal and docs

- Six specs with a real slow→fast replacement have no TLA+ model and no exemption note: `a352881`, `ascii_valid`, `concat_reversed`, `digit_multiply`, `euler_quadratic_primes`, `integer_period`.
- `Cegis` is the only module without a decoy cfg.
- `formal/README.md:244-552` lists 110 of 202 model cfgs and 194 of 212 decoy cfgs; `:22` says "3–796k states" (smallest is 2) and "under 80 s" (`RevDist` took 94 s alone).
- `README.md:830-831` convergence counts are stale (demo now: 9867 programs, 751 trees, 235 behaviours); the "Built-in problems" table is missing `digit_multiply`.
- `docs/SPEC.md` is stale (key list, `ProofDomain` flags, return types) and still contains an author instruction at `:105`.
- Layout trees in `AGENTS.md`/`README.md` omit `src/quadfix/paths.py`; the `samples/` list omits `tchoukaillon*.py`.
- Handover notes in `docs/handover/` still list work that is done (`multi_pattern_search`, `weighted_interval_scheduling`, most of Tier E3); their baselines say 117/142 specs, now 210.

## Verified clean

- `SPECS` ↔ `library.toml` are structurally consistent: every spec has non-decoy and decoy impls, no orphans, no duplicate sources, all decoys caught, all impls pass.
- No oracle can be satisfied by a constant; ten oracles were re-derived independently (3000 random inputs each, 0 mismatches).
- No unseeded randomness; `config.py` handles bool/int, NaN/inf, unknown keys and bad TOML.
- SARIF output validates against the 2.1.0 schema.
- Lean builds with no `sorry` and only `propext`/`Quot.sound`; 201/202 TLA+ model cfgs and 211/212 decoy cfgs behave (excluding `Tchoukaillon`).
- `prototypes/` untouched since the initial commit.

## Fixes applied (2026-12-15, after the review)

Committed on master: `26223c8` .. the docs commit for this section.

- **Soundness:** `proof.py` only prunes a branch Z3 answered `unsat` for; a negative
  `-n` is a usage error and `prove_equivalent` rejects it; the six arity-2 specs get
  a real `ProofDomain` (or `nested=True` where the input is bytes); `quadfix prove`
  loads the target under a time budget and maps a load failure to exit 2;
  `Tchoukaillon.tla` parses, its `Prefix` is a real prefix sum, and its decoy cfg
  checks `FinalCorrect` (it now violates it).
- **Bugs:** amortization rejects a refilled container; a known container kind
  survives an unknown assignment; `copy_args` copies nested trees/dicts up to a
  depth; `ensure_imports` sees module-level imports only; `behaviour_signature`
  handles any arity; `fit_slope` never divides by zero (NaN instead), and
  `bound_rank`/`degree` stop under-rating `O(log n)` and `between n and n^2`;
  CLI sizes and budget are validated with usage errors, `-h` works with a broken
  config, a non-UTF-8 source is a clean error; the demo picks the duplicate
  examples by behaviour and stays inside one spec; `load_target` restores
  `sys.path` on failure; the queue rewrite refuses a rebound loop variable;
  `release.sh`/`bumpversion.cfg` bump correctly (verified on a copy); the tree
  pipeline's NaN check can fire, it checks every row, and its output cannot land
  inside the repo.
- **Tests:** exit codes 1 and 3 are asserted; the weak assertions (prove return
  codes, replay test, rewrite report, cegis bench) check the real outcome;
  equivalence tests compare against an independent control first; library order
  is no longer assumed; the timing test skips under a tracer; the z3-optional
  subprocess extends `PYTHONPATH`; `conftest` restores `sys.path`/`sys.modules`.
- **CI/config:** byte-order sort for the baselines, SHA-pinned actions, ruff
  `py311`, pre-commit ruff matches `uv.lock`, unused test deps removed.
- **Formal:** a `Cegis` decoy cfg (a correct candidate pruned by an unrelated
  counterexample); `Prover.tla` now models proof.py's path exploration with two
  decoys (unknown treated as infeasible; unknown at the final check trusted);
  full sweep after the changes: every model passes and every decoy violates.
  `tests/test_formal.py` keeps it from rotting again: every cfg must pair with a
  module, and every `.tla` must pass SANY (skipped without `tla2tools.jar`).

Still open, deliberately: `analyze_program`/`print_report` complexity (baselined
debt, a risky split), the baseline files' stale entries (cannot be re-derived
offline against CI's pinned tool versions), comments on 31 `[[impl]]` entries,
the duplicated test helpers, a candidate cap in `cegis`, the ~205 MB case cache,
`_dead_after`'s per-loop rescan, and the PyPI workflow's token-vs-OIDC choice
(needs to know whether trusted publishing is configured).
