#!/usr/bin/env bash
# Run the tree-analysis stages: extract -> analyze -> report -> check.
# Output goes outside the repo (default: $TMPDIR/quadfix-tree-pipeline).
#   tools/tree_pipeline/run.sh [OUT_DIR]
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-${TMPDIR:-/tmp}/quadfix-tree-pipeline}"

python3 "$HERE/extract_features.py" --out "$OUT"
python3 "$HERE/analyze.py" --features "$OUT/features.json" --out "$OUT"
python3 "$HERE/report.py" --out "$OUT"
python3 "$HERE/selfcheck.py" --out "$OUT"
echo "report: $OUT/report.md"
