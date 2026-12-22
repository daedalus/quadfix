#!/usr/bin/env python3
"""Cross-check stage of the quadfix tree-analysis pipeline.

Run every non-decoy [[impl]] on its spec's worst-case inputs, count executed
lines at growing sizes, and compare the growth with the static AIR bound:

  silent     the bound is linear or better, the lines grow like n^2, and no caveat
             says the bound may be too low: an AIR gap
  caveated   the same, but AIR says so (recursion, while trips, enumeration)
  flat       the bound is quadratic or worse, the lines grow no faster than n. Not
             an error by itself: C builtins count as one line, and a spec's n may
             be a value or a matrix side

Line counts are deterministic, so this is an independent label: features.json's
classes are the AIR bound itself. Executes the impls (like the demo), each call
stopped after LINE_BUDGET lines. Pure Python: no numpy.

Usage:
    python3 crosscheck.py [--repo REPO] [--out DIR]
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"
SIZES = (50, 100, 200)
LINE_BUDGET = 200_000  # per call: enough for n^2 at the largest size
QUADRATIC_DEGREE = 2
SLOW_SLOPE = 1.6  # growth_label's "~n^2"
FLAT_SLOPE = 1.25  # growth_label's "~n"


def verdict(bound: str, slope: float | None, caveats: list[str]) -> str:
    """e.g. ("O(n)", 2.0, []) -> "silent"; an unmeasured slope -> "unmeasured"."""
    # quadfix false positive: reports O(n^2) for texts x caveats, but both are a few lines.
    from quadfix.air import UNDERCOUNT_CAVEATS
    from quadfix.growth import degree

    if slope is None:
        return "unmeasured"
    slow_bound = degree(bound) >= QUADRATIC_DEGREE
    if slow_bound:
        return "flat" if slope < FLAT_SLOPE else "agree"
    if slope < SLOW_SLOPE:
        return "agree"
    known = any(text in c for text in UNDERCOUNT_CAVEATS for c in caveats)
    return "caveated" if known else "silent"


def crosscheck(name: str, src: str, spec, sizes=SIZES, budget=LINE_BUDGET) -> dict:
    """One impl's static bound, measured slope and verdict."""
    from quadfix.air import extract_air
    from quadfix.analysis import measure_target
    from quadfix.common import load

    air = extract_air(src)
    growth = measure_target(load(src, f"crosscheck:{name}"), spec.worst, list(sizes), budget)
    return {
        "name": name,
        "spec": spec.name,
        "bound": air.bound,
        "slope": growth["slope"],
        "verdict": verdict(air.bound, growth["slope"], air.uncertainties),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(Path(a.repo).resolve() / "src"))
    from quadfix.library import LIBRARY_SOURCES
    from quadfix.specs import SPECS

    rows = [
        crosscheck(name, src, SPECS[spec_name])
        for name, spec_name, decoy, src in LIBRARY_SOURCES
        if not decoy
    ]
    counts: dict[str, int] = {}
    for r in rows:
        counts[r["verdict"]] = counts.get(r["verdict"], 0) + 1
    result = {
        "sizes": list(SIZES),
        "line_budget": LINE_BUDGET,
        "n_impls": len(rows),
        "counts": counts,
        "impls": rows,
    }
    (out / "crosscheck.json").write_text(json.dumps(result, indent=1))
    print(f"{len(rows)} impls: " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    print(f"wrote {out / 'crosscheck.json'}")


if __name__ == "__main__":
    main()
