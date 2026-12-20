# tree_pipeline

Static analysis of the `[[impl]]` parse trees in `src/quadfix/library.toml`:
complexity classes, spec strata, the slow→fast playbook, decoy near-miss diffs,
clone groups, how well tree shape predicts class or decoy-ness, and the
pattern→rewrite-mechanism matrix (the `quadfix.mechanisms` join). Impl code is
never executed. Parse trees and bounds come from `quadfix.air`.

```bash
tools/tree_pipeline/run.sh [OUT_DIR]   # default: $TMPDIR/quadfix-tree-pipeline
```

| stage | script | output |
|---|---|---|
| extract | `extract_features.py` | `features.json`: per-impl tree features, AIR bound + tags, tree hashes, repo HEAD |
| analyze | `analyze.py` | `analysis.json`: census, strata, playbook, near-miss, clones, mechanisms, LOO-CV experiments |
| fingerprint | `fingerprint.py` | `fingerprints.json`: node type × loop-depth fingerprints, near-duplicate pairs and clusters, masked-token check; `--coverage` runs CEGIS on clustered specs (sketch gaps) |
| spectral | `spectral.py` | `spectral.json`: PCA/HOSVD of the per-impl matrix cube (type→type and type × loop depth), slow-vs-fast accuracy vs `loop_nest >= 2`, transposed (types as samples: type PCs, similar type pairs, depth-level cosine, type-axis reduction); needs numpy (`test` extra) |
| rref | `rref.py` | `rref.json`: exact Gaussian elimination on the same cube (`cube.py`): exact vs 90%-energy rank per unfolding, identical-matrix impls, exact feature relations (laws vs coincidences), per-impl rank, grammar laws every impl must satisfy; needs numpy |
| tensor | `tensor.py` (+ `cp.py`) | `tensor.json`: nonnegative CP rank sweep (fit, core consistency, slow-vs-fast accuracy), chosen rank, seed stability, Tucker fit, components, per-impl loadings/dominant component/residual; needs numpy |
| report | `report.py` | `report.md`, rendered from the JSONs only; §10 lists the grammar laws from `rref.json`, §11 the CP/Tucker summary from `tensor.json` |
| check | `selfcheck.py` | exit code: outputs exist, strata partition the specs, census sums match, grammar laws hold (`rref.json`, when present) |

Each script takes `--repo` (default: this checkout) and `--out`. Output stays
outside the repo (AGENTS.md rule 6). `report.md` flags a dirty working tree.
Labels are static estimates; see §12 of the report for caveats.
`fingerprint.py --coverage` is the one stage that executes code: CEGIS runs
oracles and sketch candidates, never the impls. Spectral result: the cube
recovers one bit (anything nested two loops deep) and no more than
`loop_nest >= 2`; use fingerprints for clustering, not complexity. Transposed,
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
falls below the majority guess).
