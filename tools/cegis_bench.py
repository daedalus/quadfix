#!/usr/bin/env python3
"""Stage: CEGIS synthesizer benchmark.

Runs the sketch synthesizer over every spec (or a subset) and reports which
specs it can build a verified replacement for, from which sketch, at what
cost, split by rewrite mechanism. Run before and after changing SKETCHES and
diff the JSON (--out): coverage must only grow, and the specs a sketch family
was added for must appear in it.

Usage:
    python3 cegis_bench.py [--specs a,b,c] [--out FILE] [--quiet]
"""

import argparse
import json
import sys
import time
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

sys.path.insert(0, str(REPO_ROOT / "src"))

from quadfix.cegis import SKETCHES, cegis  # noqa: E402
from quadfix.mechanisms import mechanism_of  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--specs", default=None, help="comma-separated spec names (default: all)")
    ap.add_argument("--out", default=None, help="also write the results as JSON")
    ap.add_argument("--quiet", action="store_true", help="only print the totals")
    A = ap.parse_args()

    names = A.specs.split(",") if A.specs else list(SPECS)
    unknown = [n for n in names if n not in SPECS]
    if unknown:
        sys.exit(f"cegis_bench: unknown specs: {', '.join(unknown)}")

    rows = []
    start = time.perf_counter()
    # quadfix false positive: reports O(n^2) for the per-spec loop x the solution
    # comprehensions, but a spec's solutions are bounded by the number of sketch
    # families (5), so the loop is linear in the specs benched.
    for name in names:
        t0 = time.perf_counter()
        result = cegis(SPECS[name], SKETCHES)
        seconds = round(time.perf_counter() - t0, 3)
        rows.append(
            {
                "spec": name,
                "mechanism": mechanism_of(name),
                "solved": bool(result.solutions),
                "sketches": sorted({s.sketch for s in result.solutions}),
                "candidates": result.stats["candidates"],
                "verifier_calls": result.stats["verifier calls"],
                "counterexamples": result.stats["counterexamples learned"],
                "seconds": seconds,
            }
        )
        if not A.quiet:
            mark = "solved " if result.solutions else "none   "
            fams = ",".join(sorted({s.sketch for s in result.solutions})) or "-"
            print(f"  {mark}{name:28s} {fams:16s} {seconds:7.3f}s")

    # ---- totals, split by mechanism -----------------------------------------------
    solved = [r for r in rows if r["solved"]]
    by_mech = Counter(r["mechanism"] or "unmeasured" for r in rows)
    solved_by_mech = Counter(r["mechanism"] or "unmeasured" for r in solved)
    by_sketch = Counter(sk for r in solved for sk in r["sketches"])

    print(
        f"\n== {len(solved)}/{len(rows)} specs synthesized "
        f"({len(solved) / len(rows):.0%}) in {time.perf_counter() - start:.1f}s =="
    )
    for mech in sorted(by_mech):
        hit, total = solved_by_mech[mech], by_mech[mech]
        print(f"  {mech or 'unmeasured':32s} {hit:>3}/{total:<3}")
    for sketch, hits in sorted(by_sketch.items()):
        print(f"  sketch {sketch:12s} solves {hits} specs")

    if A.out:
        out = {
            "n_specs": len(rows),
            "n_solved": len(solved),
            "total_seconds": round(sum(r["seconds"] for r in rows), 3),
            "by_mechanism": {m: [solved_by_mech[m], by_mech[m]] for m in by_mech},
            "by_sketch": dict(by_sketch),
            "rows": rows,
        }
        Path(A.out).write_text(json.dumps(out, indent=1) + "\n")
        print(f"wrote {A.out}")


if __name__ == "__main__":
    main()
