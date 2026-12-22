"""ImpactGuard on the staged Python files outside the given directories.

`impactguard-check-staged` lists the staged files itself (`git diff --cached`),
so the hook's `exclude: ^(prototypes|samples|tests)/` never applied: a changed
test parametrize list blocked commits as a breaking API change. This entry
skips the directories it is given and runs the same pipeline on the rest.

It lists the files itself: pre-commit passes no deleted file, so removing a
whole module went unchecked.

Usage: python tools/impactguard_staged.py [SKIPPED_DIR/ ...]
"""

from __future__ import annotations

import os
import subprocess
import sys

from impactguard.__main__ import _extract_staged_files as extract_staged
from impactguard.__main__ import _print_pipeline_summary as print_summary
from impactguard.pipeline import run_pipeline

REENTRY_ENV = "SKIP_SIGNATURE_HOOK"  # impactguard's own guard against nested hook runs
PY_SUFFIX = ".py"
# impactguard <= 0.1.23 checks nothing when no staged file has content left
# (one deleted module): this file, compared with itself, is always there
ANCHOR = "tools/impactguard_staged.py"
# --no-renames: a rename is its old path (D) and its new one (A); -z: no quoting
STAGED = ["git", "diff", "--cached", "--name-only", "--no-renames", "--diff-filter=ACMD", "-z"]


def staged_files() -> list[str]:
    """Paths of the staged files, deleted ones included."""
    listing = subprocess.run(STAGED, capture_output=True, text=True, check=True)
    return listing.stdout.split("\0")[:-1]


def main(argv: list[str]) -> int:
    """0 when the gate passes (or there is nothing to check), 1 when it blocks."""
    if os.environ.get(REENTRY_ENV):
        return 0
    skipped = tuple(argv)
    files = [f for f in staged_files() if f.endswith(PY_SUFFIX) and not f.startswith(skipped)]
    if not files:
        return 0
    if ANCHOR not in files:
        files.append(ANCHOR)

    # same steps as impactguard's check_staged, on that file list
    os.environ[REENTRY_ENV] = "1"
    try:
        extracted = extract_staged(files)
        if extracted is None:
            return 0
        old_paths, new_paths, old_base, new_base = extracted
        result = run_pipeline(
            old_files=old_paths or None,
            new_files=new_paths,
            old_base_path=old_base,
            new_base_path=new_base,
            skip_feedback_calibration=True,
        )
        print_summary(result)
        return 1 if result.get("gate", {}).get("blocked", False) else 0
    finally:
        os.environ.pop(REENTRY_ENV, None)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
