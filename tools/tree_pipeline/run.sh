#!/usr/bin/env bash
# Run the tree-analysis stages: extract -> analyze -> fingerprint -> spectral -> rref -> tensor -> coverage -> report -> check.
# Output goes outside the repo (default: $TMPDIR/quadfix-tree-pipeline).
#   tools/tree_pipeline/run.sh [OUT_DIR]
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-${TMPDIR:-/tmp}/quadfix-tree-pipeline}"

# Resolve a relative OUT now (the stages may run from another cwd) and refuse
# to write tool output inside the repo
OUT="$(realpath -m "$OUT")"
REPO="$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || true)"
if [ -n "$REPO" ] && case "$OUT" in "$REPO"|"$REPO"/*) true;; *) false;; esac; then
    echo "error: OUT ($OUT) is inside the repo; pick a path outside it" >&2
    exit 1
fi

python3 "$HERE/extract_features.py" --out "$OUT"
python3 "$HERE/analyze.py" --features "$OUT/features.json" --out "$OUT"
python3 "$HERE/fingerprint.py" --out "$OUT" --coverage
python3 "$HERE/spectral.py" --features "$OUT/features.json" --out "$OUT"
python3 "$HERE/rref.py" --features "$OUT/features.json" --out "$OUT"
python3 "$HERE/tensor.py" --features "$OUT/features.json" --out "$OUT"
python3 "$HERE/coverage.py" --out "$OUT"
python3 "$HERE/report.py" --out "$OUT"
python3 "$HERE/selfcheck.py" --out "$OUT"
echo "report: $OUT/report.md"
