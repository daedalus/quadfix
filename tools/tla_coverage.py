#!/usr/bin/env python3
"""Which library problems have a TLA+ model.

Usage:
    python3 tools/tla_coverage.py [FILTER]

Derived from SPECS, the [[impl]] names in library.toml and the comment headers
of formal/tla/*.tla. A model covers a problem when its header names the
problem or one of its impls. Problem granularity: "modeled" means some model
reaches the problem, not that every impl is covered.
"""

import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "src"))

from quadfix.acl import LIBRARY_SOURCES, SPECS  # noqa: E402

TLA_DIR = REPO_ROOT / "formal" / "tla"
_COMMENT = re.compile(r"\(\*.*?\*\)|\\\*[^\n]*", re.S)  # (* block *) and \* line
_WORD = re.compile(r"[A-Za-z_]\w*")


def _header_words(model: Path) -> set[str]:
    # identifiers in the model's comments: `power_swap_pairs_rolling` names an impl
    return set(_WORD.findall(" ".join(_COMMENT.findall(model.read_text()))))


def modeled() -> dict[str, set[str]]:
    """Problem name -> names of the models whose header reaches it."""
    # quadfix false positive: reports O(n^2), and it is models x specs set intersections, but over
    # the repo's few hundred models and specs it runs once in under 0.2 s.
    names: dict[str, set[str]] = {spec: {spec} for spec in SPECS}
    for impl, spec, _decoy, _src in LIBRARY_SOURCES:
        names[spec].add(impl)

    out: dict[str, set[str]] = {}
    for model in sorted(TLA_DIR.glob("*.tla")):
        words = _header_words(model)
        for spec, own in names.items():
            if own & words:
                out.setdefault(spec, set()).add(model.stem)
    return out


def report(pattern: str = "") -> str:
    """Modeled problems with their models, then the unmodeled ones."""
    # quadfix false positive: reports O(n^2) for sorted() per spec, but each call sorts only that
    # spec's own models: linear in the hits.
    hits = modeled()
    shown = [s for s in SPECS if pattern in s]
    lines = ["MODELED"]
    lines += [f"  {s}: {', '.join(sorted(hits[s]))}" for s in shown if s in hits]

    lines.append("NOT MODELED")
    lines += [f"  {s}" for s in shown if s not in hits]

    done = sum(s in hits for s in shown)
    lines.append(f"{done}/{len(shown)} problems modeled")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    print(report(args[0] if args else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
