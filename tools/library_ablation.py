#!/usr/bin/env python3
"""Stage: what quadfix still detects with every library impl removed.

The [[impl]] sources become plain input: LIBRARY_SOURCES and the similarity
index are emptied, then each source is analysed as user code, twice:

  specs kept     identification by behaviour, and a CEGIS replacement
  specs removed  static bound, measured growth, CEGIS against the function
                 itself, mechanical rewrites: what unknown code gets

An impl was written to pass its own spec, so "identified" is an upper bound for
user code. Two controls: no decoy may be identified as its own spec (exit 1),
and each sketch found without specs is checked against the spec afterwards.

The full run takes about 3 minutes on 4 cores; use --specs for a part.

Usage:
    python3 library_ablation.py [--specs a,b,c] [--jobs N] [--out FILE] [--quiet]
"""

import argparse
import json
import multiprocessing
import os
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from contextlib import contextmanager
from enum import StrEnum
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

sys.path.insert(0, str(REPO_ROOT / "src"))

from quadfix import analysis, similarity  # noqa: E402
from quadfix.air import extract_air, ts_function, ts_parse  # noqa: E402
from quadfix.cegis import SKETCHES, cegis  # noqa: E402
from quadfix.common import load  # noqa: E402
from quadfix.growth import degree  # noqa: E402
from quadfix.library import LIBRARY_SOURCES  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402

# The CLI defaults. A 500k budget is no shortcut: it loses 7 of 22 sketches.
BUDGET = 3_000_000
SIZES = [50, 100, 200, 400]
TIME_SIZES = [500, 1000, 2000, 4000]
IDENTIFY_BUDGET = BUDGET // 10  # as in analyze_program
IMPORTS = "import heapq\nfrom collections import deque\n"  # the namespace load() gives an impl


class Kind(StrEnum):
    SLOW = "slow"  # a spec's first non-decoy impl: its reference
    FAST = "fast"
    DECOY = "decoy"


def corpus(names: list[str]) -> list[tuple[str, str, Kind, str]]:
    """(name, spec, kind, src) of every impl of the named specs."""
    wanted, seen, rows = set(names), set(), []
    for name, spec, decoy, src in LIBRARY_SOURCES:
        if spec not in wanted:
            continue
        kind = Kind.DECOY if decoy else Kind.FAST if spec in seen else Kind.SLOW
        if not decoy:
            seen.add(spec)
        rows.append((name, spec, kind, src))
    return rows


def empty_library() -> None:
    """Per worker process: no impl is left to match, rank or compare with."""
    analysis.LIBRARY_SOURCES = []
    similarity._impl_counts = lambda: []


@contextmanager
def no_specs() -> Iterator[None]:
    kept = dict(SPECS)
    SPECS.clear()
    try:
        yield
    finally:
        SPECS.update(kept)


def identified(name: str, src: str) -> str | None:
    node = ts_function(ts_parse(src))
    return analysis._identify_target(load(src, name), extract_air(src), node, IDENTIFY_BUDGET)[0]


def blind_report(name: str, src: str) -> dict:
    """analyze_program on the source as a file, with --rewrite, and no specs."""
    text = IMPORTS + src
    with tempfile.TemporaryDirectory() as tmp, no_specs():
        path = os.path.join(tmp, "target.py")
        Path(path).write_text(text, encoding="utf-8")
        opts = argparse.Namespace(
            function=[name],
            run=True,
            rewrite=os.path.join(tmp, "out.py"),
            input_gen=None,
            sizes=SIZES,
            time_sizes=TIME_SIZES,
            budget=BUDGET,
        )
        return analysis.analyze_program(path, text, opts)


def superlinear(measure) -> bool:
    return isinstance(measure, dict) and degree(measure.get("label") or "") > 1


def blind_findings(name: str, spec: str, src: str) -> dict:
    report = blind_report(name, src)
    dyn = next(f for f in report["functions"] if f["name"] == name)["dynamic"]
    found = dyn.get("synthesis")
    wrong = None
    if found:
        # the sketch agreed with fn on guessed inputs only: ask the real spec
        cex, _checked = SPECS[spec].verify(load(found["source"], f"blind:{name}"))
        wrong = str(cex) if cex else None
    return {
        "modelled": isinstance(dyn.get("growth"), dict),
        "measured": superlinear(dyn.get("growth")) or superlinear(dyn.get("timing")),
        "sketch": found and found["sketch"],
        "sketch_wrong": wrong,
        "mechanical": sorted(
            r["function"].rpartition(":")[2] for r in report["rewrites"] if r.get("applied")
        ),
    }


def ablate(impl: tuple[str, str, Kind, str]) -> dict:
    name, spec, kind, src = impl
    air = extract_air(src)
    row = {
        "impl": name,
        "spec": spec,
        "kind": kind,
        "bound": air.bound,
        "static": degree(air.bound) > 1 or bool(air.hidden),
        "caveats": air.uncertainties,
        "identified": identified(name, src),
    }
    if kind is Kind.SLOW:
        # guarded specs refuse a sketch: only a library impl carries their guard
        solved = bool(cegis(SPECS[spec], SKETCHES).solutions)
        row["replacement"] = solved and not SPECS[spec].guarded
        row.update(blind_findings(name, spec, src))
    return row


def print_line(label: str, hits: list, total: list) -> None:
    print(f"  {label:44s} {len(hits):>4}/{len(total)}")


def of_kind(rows: list[dict], kind: Kind) -> list[dict]:
    return [r for r in rows if r["kind"] == kind]


def having(rows: list[dict], key: str) -> list[dict]:
    return [r for r in rows if r[key]]


def own_spec(rows: list[dict]) -> list[str]:
    return [r["impl"] for r in rows if r["identified"] == r["spec"]]


def print_kept(rows: list[dict]) -> list[str]:
    """The counts with specs; returns the decoys identified as their own spec."""
    slow, fast = of_kind(rows, Kind.SLOW), of_kind(rows, Kind.FAST)
    decoys = of_kind(rows, Kind.DECOY)
    leaked = own_spec(decoys)

    print("\n== library removed, specs kept ==")
    print_line("slow impls identified as their spec", own_spec(slow), slow)
    print_line("fast impls identified as their spec", own_spec(fast), fast)
    print_line("slow impls with a replacement (CEGIS)", having(slow, "replacement"), slow)
    print_line("control: decoys passed as their spec", leaked, decoys)
    return leaked


def print_blind(rows: list[dict]) -> None:
    """The counts without specs."""
    slow, fast = of_kind(rows, Kind.SLOW), of_kind(rows, Kind.FAST)
    modelled, found = having(slow, "modelled"), having(slow, "sketch")

    print("\n== library and specs removed ==")
    print_line("slow impls flagged by the static bound", having(slow, "static"), slow)
    print_line("fast impls flagged by the static bound", having(fast, "static"), fast)
    print_line("slow impls measured superlinear", having(modelled, "measured"), modelled)
    print_line("slow impls with a sketch suggested", found, slow)
    print_line("control: sketches the spec refutes", having(found, "sketch_wrong"), found)
    print_line("slow impls rewritten mechanically", having(slow, "mechanical"), slow)
    for sketch, hits in sorted(Counter(r["sketch"] for r in found).items()):
        print(f"    sketch {sketch:14s} {hits}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--specs", default=None, help="comma-separated spec names (default: all)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count(), help="worker processes")
    ap.add_argument("--out", default=None, help="also write the rows as JSON")
    ap.add_argument("--quiet", action="store_true", help="only print the totals")
    A = ap.parse_args()

    names = A.specs.split(",") if A.specs else list(SPECS)
    unknown = [n for n in names if n not in SPECS]
    if unknown:
        sys.exit(f"library_ablation: unknown specs: {', '.join(unknown)}")

    # spawn: a fork would copy whatever the parent already cached
    with multiprocessing.get_context("spawn").Pool(A.jobs, empty_library) as pool:
        rows = list(pool.imap(ablate, corpus(names)))

    if not A.quiet:
        for r in rows:
            print(f"  {r['kind']:6s}{r['impl']:36s} {r['bound']:14s} {r['identified'] or '-'}")
    leaked = print_kept(rows)
    print_blind(rows)
    if A.out:
        Path(A.out).write_text(json.dumps(rows, indent=1) + "\n")
        print(f"wrote {A.out}")
    if leaked:
        sys.exit(f"library_ablation: decoys identified as their spec: {', '.join(leaked)}")


if __name__ == "__main__":
    main()
