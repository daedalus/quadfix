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
| report | `report.py` | `report.md`, rendered from the JSONs only |
| check | `selfcheck.py` | exit code: outputs exist, strata partition the specs, census sums match |

Each script takes `--repo` (default: this checkout) and `--out`. Output stays
outside the repo (AGENTS.md rule 6). `report.md` flags a dirty working tree.
Labels are static estimates; see §10 of the report for caveats.
