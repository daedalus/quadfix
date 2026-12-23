# AGENTS.md — quadfix

`quadfix` finds quadratic code in Python programs, explains why it is quadratic, and
replaces recognized problems with a verified linear version (tests, CEGIS, optional Z3
proofs). `formal/` holds TLA+ models and Lean 4 proofs of the replacements.

`--run` imports and executes user code: any bug in its budgeting or import path runs
someone else's program unguarded.

## References (read on demand)

| File | Open when |
|------|-----------|
| `README.md` | Changing CLI flags, output, exit codes, specs, or what is claimed as proven. |
| `formal/README.md` | Touching a linear replacement, a decoy, or the `cegis` loop. |
| `docs/LIBRARY_ANATOMY.md` | Adding or changing a library problem or pattern (spec, `[[impl]]`s, sketches, probes, proof domains, TLA+ models). |

## Hard Rules

### Scope and conventions

0. Always make surgical changes.
1. **Always follow existing conventions.** Before adding anything, find the closest existing example and match it: section placement, naming, function shape, flag names, error handling, comment style. Concretely:
   - New problems register in `SPECS`; implementations (fast, slow, decoy) as `[[impl]]` in `library.toml` (loaded into `LIBRARY_SOURCES`); sketches in `SKETCHES`.
   - Code goes in the concern module under `src/quadfix/` that matches it (see Layout). `acl.py` is a compatibility facade, not an implementation home.
   - If a convention appears wrong, fix it in one place for everything rather than working around it locally, and say so.
   - Always maintain descriptive names for the problems being added to the library.
2. Never bypass the pre-commit hooks (`--no-verify`). Fix the warnings, then recommit.
3. Always fix impactguard breaking changes.
4. `SPECS` is the single source of truth for problems. `--run`, CEGIS, `prove` and the demo derive from it; never hardcode spec names elsewhere.
5. `prototypes/` is verbatim history. Never edit it.
6. Never commit binaries or tool output: `tla2tools.jar`, `formal/lean/.lake/`, TLC `states/`, `--rewrite` output. Write artifacts outside the repo.
7. Before deleting code, find where it should be wired first; if not found, clean up. Stay strictly within the scope of the removal.
8. Do not nuke the repo.
9. Always make sure new functionality is wired up where needed.
10. No new runtime dependencies. tree-sitter is required, Z3 optional: Z3 code must degrade cleanly without it, and its tests must skip.
11. For random, use a seeded `random.Random(seed)` instance; never the module-level `random`.
12. `try: ... except: pass` is a bad pattern.
13. Don't touch code unrelated to the change, including comments. Minimize changed lines.
14. Do not create artifacts in the source dir.

### Soundness

15. Never report "proved" for a result that is unsupported, inconclusive or timed out. Keep README §"What is and isn't proven" true.
16. A rewrite that fails re-verification or its proof is withheld, never applied.
17. Exit codes are API: `quadfix` 0/1/2, `quadfix prove` 0/1/2/3. Changing one is a breaking change.
18. Every call into user code under `--run` stays line-budgeted.
19. **Always run the control against itself; it's what exposes a broken oracle.** When a test compares an implementation against a reference, also compare the reference against itself and assert that control passes first. Every decoy must still be caught; every TLA+ `_decoy.cfg` must still report a violation. An oracle that cannot fail on identical inputs is not an oracle.
20. **Formal models follow the code.** A change to a linear replacement, a decoy, `cegis` or `CallGraph` (`air.py`) updates its hand translation in `formal/tla` / `formal/lean`, then: TLC passes every model and fails every decoy cfg; `lake build` passes with no `sorry` and no axioms beyond `propext` and `Quot.sound`. Turn any counterexample into a `test_regression_<brief_description>` test. Pure helpers and doc-only changes are exempt; say "exempt: pure function" in the commit message. Every time a bug is fixed, ask why the TLA+ models did not find it before, and close that gap in the model.

### Testing

21. Bug fix: write the test first, watch it fail, then fix and watch it pass.
22. New feature: test first (TDD), same loop.
23. Every new feature gets one falsification test and one adversarial test.
24. Every fixed bug gets a regression test named `test_regression_<brief_description>`. If its trigger has a shape, also add a regression mutator to `REGRESSION_MUTATORS` in `tools/fuzzkit/regress.py`.
25. No retry-until-random-hit loops (`for _ in range(N): if cond: break`). Seed or script the RNG and assert the exact output.
26. No hardcoded counts in tests (cases, candidates, programs, behaviours). Use `>=` for minimum bounds; they change whenever a spec or sketch is added.
27. Equivalence assertions derive one side independently of the code under test.
28. Every test cleans up after itself.
29. Think of edge cases: empty input, length 1, all equal, NaN, `1 == True`, unhashable elements, negative values.
30. If the user says a test hangs, read the code instead of running it.
31. Doc-only changes (`*.md`, comments, docstrings) run no tests.

### Performance

32. Always look for an O(n) version of any O(n²) algorithm. This tool exists for it.
33. **Never slower.** Ship a behaviour-preserving speedup only if it is never slower at any realistic input size (interleaved min-of-N; a loss within noise is not slower — re-measure). Gains > 7.5% are meaningful; smaller never-slower gains still ship. Use `quadfix demo --quick` as the end-to-end check.
34. Check that features and fixes add no speed regression.
35. Keep memory bounded.
36. **Push ifs up, fors down.** Decide modes once and bind the result; hand functions the whole batch; hoist loop invariants.
37. Run `lizard --CCN=15` on changed modules and fix new warnings.

### Code style

38. No magic numbers or strings: extract recurring or meaningful values into constants or enums. Keep self-explanatory one-offs inline.
39. Reduce indentation. Avoid the arrow anti-pattern; use early return and `continue`.
40. Function names under 30 characters.
41. Enums instead of booleans for function parameters.
42. Empty lines between logical blocks.
43. A short comment per block: *what* and *why*, with an example when possible.
44. A big class with many members is preferable to a big procedure.
45. Keep the pipeline layered by module: common → specs/library → air/growth/signatures → cegis/targets/fragments/effects/sarif/tensor/similarity/adapters/views → proof/oracle → analysis/demo → cli. A module imports only from lower layers; `acl.py` is a facade and imports everything.

### Process and communication

46. Always create TODOs. Commit and push after tests pass; don't re-run tests after pushing. Do not add already completed items to TODOs only pending, we dont want a false sense of accomplishment, and update TODOs on completion.
47. When told to commit, commit and push. No questions.
48. Use subagents for multi-file exploration or long tasks.
49. Plans include code sketches and a section on wiring the feature in.
50. When planning, test small pieces: copy the function and test it in isolation.
51. Human-facing text (comments, commits, replies): as few words as possible.
52. No superlatives or praise. Give the cold hard truth.
53. Keep docs brief and current. Update `README.md` for anything user-visible.
54. **Evidence over assumptions. Verification over confidence.**
55. Do not run the full pytest suite only affected tests.
56. A bug found while prototyping a new library implementation is a decoy, not just a fix: keep the buggy version as a `decoy = true` `[[impl]]` whose comment states the minimal input exposing it, and test that counterexample.


## Workflow: finish a task

1. Create a TODO tracking the work.
2. Make surgical changes; every fixed bug ships with a regression test.
3. `python3 -m pytest -q --timeout=60 tests` — must be green.
4. `ruff format .` and `ruff check .`.
5. If formal models are affected, run TLC and `lake build` (Rule 20).
6. Update docs (Rule 53).
7. `git commit` — hooks run ruff and impactguard (pytest was step 3). Fix warnings, recommit, push.

## Workflow: add a problem

Read `docs/LIBRARY_ANATOMY.md` first: it maps every piece of the library
(`SPECS`, `library.toml`, sketches, probes, proof domains, TLA+ models) and
the checklist below in full.

1. Write the spec from the mathematical definition: oracle, bounded-exhaustive inputs, random inputs. Register it in `SPECS`.
2. Add slow, fast and decoy implementations to `library.toml`. The decoy must fail with a minimal counterexample. Then run `python tools/similarity_index.py`.
3. If CEGIS should find it, add or extend a sketch in `SKETCHES`.
4. Run `python -m quadfix demo` — it must end with "All self-checks passed."
5. Add a `formal/tla` model with a decoy cfg (Rule 20) and a README row.

## Commands

| Command | Description |
|---------|-------------|
| `pip install -r requirements.txt` | tree-sitter, tree-sitter-python |
| `pip install -r requirements-smt.txt` | Optional z3-solver (`--prove`) |
| `pip install pre-commit ruff impactguard pytest pytest-timeout lizard && pre-commit install --hook-type pre-commit --hook-type post-commit` | Dev tools and hooks |
| `python3 -m pytest -q --timeout=60 tests` | Test suite (prove tests skip without Z3) |
| `ruff format .` / `ruff check .` | Format / lint |
| `python -m quadfix samples/sample.py [--run] [--rewrite OUT] [--prove]` | Analyze a program |
| `python -m quadfix prove FILE F G [-n N]` | Bounded equivalence proof |
| `python -m quadfix demo [--quick]` | Self-checking laboratory |
| `python tools/fuzz.py [analyze paths mutate] [--seed N]` | Robustness fuzzer (static paths only); `--replay FILE` re-runs a saved failure |
| `cd formal/tla && java -cp tla2tools.jar tlc2.TLC -config X.cfg X.tla` | Model-check (see `formal/README.md`) |
| `cd formal/lean && lake build` | Check Lean proofs |

## Layout

```
src/quadfix/        the tool, split by concern
  common.py         small shared utilities
  specs.py          SAIR: oracles and specifications
  library.py        loads library.toml into LIBRARY_SOURCES
  library.toml      reference implementations (source strings)
  mechanisms.py     rewrite-mechanism metadata (spec -> fix family, pattern affinity)
  air.py            AIR: tree-sitter structure and mutation
  growth.py         cost growth from executed lines
  cegis.py          sketch synthesis
  views.py          methods without self, items[i].price as a list of prices
  inputs.py         guessed growth inputs for functions that do not take a list of ints
  adapters.py       known specs under another parameter order or result format
  oracle.py         the analysed function as CEGIS oracle, for code no spec matches
  signatures.py     behavioural signatures
  similarity.py     tree similarity to the library impls, for probe order (index: similarity.json)
  targets.py        target loading and parsing
  fragments.py      statement runs inside a function, as callable wrappers
  effects.py        what a function does besides returning (print, a changed global)
  mechanical.py     mechanical pattern rewrites (counting while, list-as-queue, list membership, prefix sums)
  sarif.py          SARIF 2.1.0 export of the report
  tensor.py         bilinear maps as 3-tensors: Brent check, Z3 low-rank synthesis
  config.py         [tool.quadfix] defaults from pyproject.toml
  cache.py          result cache keyed by function hashes (--cache)
  analysis.py       analysis, rewrite, report
  proof.py          Z3 bounded equivalence proofs
  demo.py           the laboratory experiment
  cli.py            argparse entry point
  paths.py          file/glob expansion for the FILE arguments
  acl.py            compatibility facade (re-exports the public API)
tools/              release.sh; ci_shard.py (test files of one CI shard); fuzz.py + fuzzkit/ (robustness fuzzer; `regress` mutators in fuzzkit/regress.py); lint_ratchet.sh (mypy/lizard baselines); scan_use_before_def.py (import-time loads of later-bound names); tree_pipeline/ (static analysis of library impl trees; coverage.py: lines spec cases never run; crosscheck.py: AIR bound vs counted lines); cegis_bench.py (CEGIS synthesis benchmark); sketcher.py (draft a Sketch from an impl); similarity_index.py (rewrite similarity.json from library.toml); tla_coverage.py (modeled vs unmodeled problems); impactguard_staged.py (pre-commit ImpactGuard on the staged files, deleted ones included, outside the directories in its `args`)
samples/            fixtures: sample.py, broken.py (syntax error), sentinel.py, tchoukaillon*.py
tests/              test_acl.py, test_prove.py, concern tests (needs z3)
formal/tla/         TLA+ models + decoy cfgs (TLC)
formal/lean/        Lean 4 proofs (lake build)
prototypes/         original prototypes, verbatim (Rule 5)
ruff.toml           lint config; per-module ratchet
```

## Code Style

- Format: `ruff format`; lint: `ruff check`. `ruff.toml` ratchets the rules inherited from the old monolith per module: fix one, delete its line; never add one.
- `tools/lint_ratchet.sh {mypy|lizard}` (CI and pre-commit) ratchets `mypy src/` and `lizard --CCN=15 -w src/` against `.github/mypy-baseline.txt` and `.github/lizard-baseline.txt`: no new entries; delete fixed ones. A linter crash fails.
- CI installs from `uv.lock` (`uv sync --locked`). After changing dependencies, run `uv lock` and commit it.
- Verify claims against code: read the source before acting on behaviour, type or API shape.
- Prefer DP over recursion.
- Hoist `len(data)` out of scan loops.
- For linting toml use tomllint.
