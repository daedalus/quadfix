"""ImpactGuard on the staged files pre-commit passes, not on every staged file.

`impactguard-check-staged` lists the staged files itself (`git diff --cached`),
so the hook's `exclude: ^(prototypes|samples|tests)/` never applied: a changed
test parametrize list blocked commits as a breaking API change. This entry
takes pre-commit's filtered filenames and runs the same pipeline on them.

Usage (pre-commit passes the files): python tools/impactguard_staged.py FILE...
"""

from __future__ import annotations

import os
import sys

from impactguard.__main__ import _extract_staged_files as extract_staged
from impactguard.__main__ import _print_pipeline_summary as print_summary
from impactguard.pipeline import run_pipeline

REENTRY_ENV = "SKIP_SIGNATURE_HOOK"  # impactguard's own guard against nested hook runs
PY_SUFFIX = ".py"


def main(argv: list[str]) -> int:
    """0 when the gate passes (or there is nothing to check), 1 when it blocks."""
    files = [f for f in argv if f.endswith(PY_SUFFIX)]
    if not files or os.environ.get(REENTRY_ENV):
        return 0

    # same steps as impactguard's check_staged, on pre-commit's file list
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
