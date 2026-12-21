# tree_pipeline

Static analysis of the `[[impl]]` parse trees in `src/quadfix/library.toml`:
complexity classes, spec strata, the slow→fast playbook, decoy near-miss diffs,
clone groups, how well tree shape predicts class or decoy-ness, and the
pattern→rewrite-mechanism matrix (the `quadfix.mechanisms` join). Only the
coverage stage executes impl code. Parse trees and bounds come from `quadfix.air`.

```bash
tools/tree_pipeline/run.sh [OUT_DIR]   # default: $TMPDIR/quadfix-tree-pipeline
```

| stage | script | output |
|---|---|---|
| extract | `extract_features.py` | `features.json`: per-impl tree features, AIR bound + tags, tree hashes, repo HEAD |
| analyze | `analyze.py` | `analysis.json`: census, strata, playbook, near-miss, clones, mechanisms, LOO-CV experiments |
| fingerprint | `fingerprint.py` | `fingerprints.json`: node type × loop-depth fingerprints, near-duplicate pairs and clusters, masked-token check; `--coverage` runs CEGIS on clustered specs (sketch gaps) |
| spectral | `spectral.py` | `spectral.json`: PCA/HOSVD of the per-impl matrix cube (type→type and type × loop depth), slow-vs-fast accuracy vs `loop_nest >= 2`, parallel analysis (PCs above column-permuted noise), LDA with whole specs held out (`spec_out`), transposed (types as samples: type PCs, similar type pairs, depth-level cosine, type-axis reduction); needs numpy (`test` extra) |
| rref | `rref.py` | `rref.json`: exact Gaussian elimination on the same cube (`cube.py`): exact vs 90%-energy rank per unfolding, identical-matrix impls, exact feature relations (laws vs coincidences), per-impl rank, grammar laws every impl must satisfy; needs numpy |
| tensor | `tensor.py` (+ `cp.py`) | `tensor.json`: nonnegative CP rank sweep (fit, core consistency, slow-vs-fast accuracy), chosen rank, seed stability, Tucker fit, components, per-impl loadings/dominant component/residual; needs numpy |
| coverage | `coverage.py` | `coverage.json`: per non-decoy impl, the lines its spec's cases never run (`missed`) and those its spec's worst-case inputs run but no case does (`hot`: code on large input the verifier never checks); runs the impls, worst-case calls capped at 20k traced lines |
| report | `report.py` | `report.md`, rendered from the JSONs only; §10 lists the grammar laws from `rref.json`, §11 the CP/Tucker summary from `tensor.json`, §12 the spec coverage from `coverage.json` |
| check | `selfcheck.py` | exit code: outputs exist, strata partition the specs, census sums match, grammar laws hold (`rref.json`, when present) |

Each script takes `--repo` (default: this checkout) and `--out`. Output stays
outside the repo (AGENTS.md rule 6). `report.md` flags a dirty working tree.
Labels are static estimates; see §13 of the report for caveats.
`fingerprint.py --coverage` executes code (CEGIS runs oracles and sketch
candidates), and `coverage.py` runs the impls on their spec's cases and
worst-case inputs; the other stages are static. Coverage result: 9 impls ran
lines on worst-case input that no spec case ran (fast paths behind gates such
as `n >= 40` or `n >= 512`); their specs now carry cases past each gate, and
`tests/test_spec_coverage.py` fails on any new hot line. Mutating one operator
or constant per impl (3792 mutants) left 21% alive, mostly on unrun lines or in
behaviour-preserving cutoffs (`n < 6` to `n < 7`): no stage. Decoys no exhaustive case catches die under
all 20 alternative random seeds (`tests/test_decoy_seeds.py` keeps it so). Spectral result: the cube
recovers one bit (anything nested two loops deep) and no more than
`loop_nest >= 2`; use fingerprints for clustering, not complexity. That holds for nearest centroid;
LDA on 60 depth PCs, specs held out, reaches 0.90 vs 0.86 (30 impls won, 8 lost;
shuffled labels: chance), mostly on single-loop impls (0.78 vs 0.61). Only 7 PCs
beat permuted noise, so the gain sits in quiet PCs that a variance cutoff drops.
The labels are AIR bounds: LDA imitates AIR, it is no second opinion. Transposed,
similar types are grammar couplings (`function_definition`/`parameters`), and
two type components classify as well as all of them. RREF result: the null space is
grammar laws (`parameters = function_definition`, one owner per `block` per
loop depth); per-impl rank of the depth matrix is the number of loop depths
used, so `rank >= 3` is `loop_nest >= 2` again. Tensor result: the depth cube's CP
components are the loop-depth levels 0, 1, >= 2 and match `loop_nest >= 2` at best;
transition components are grammar couplings and classify below it.
Tried and dropped (no stage): a 4-way impl × parent × child × loop-depth cube
(CP fit 0.26 at rank 8, accuracy below `loop_nest >= 2`), and slow-side transition
cells for naming a spec's mechanism (leave-one-spec-out 0.40 vs 0.39 for
`PATTERN_AFFINITY`-style tag votes, 185 specs; CP of a slow|fast rewrite cube
falls below the majority guess). On the same cubes, specs held out: SVD of
slow - fast difference vectors (70 specs) and whitened PCs (at most `loop_nest >= 2`),
dropping the top PC of the depth cube (0.62: that PC is the loop depth), and
distance to the non-decoy PCA subspace as a decoy detector (AUC 0.57-0.60).
