#!/usr/bin/env python3
"""Robustness fuzzer for quadfix's static paths (ported from daedalus/impactguard).

Throws malformed and pathological input at the entry points that never run
user code, and reports every uncaught exception, oracle violation or call
slower than SLOW_SECONDS:

* ``analyze``  -- fixed adversarial sources (encodings, line endings, deep
                  nesting, long chains, many functions) through static
                  analysis, the report, SARIF export and the mechanical rewrites
* ``paths``    -- FILE expansion over hidden and __pycache__ directories,
                  symlink cycles, glob characters in names; a directory and
                  its ``**`` glob must name the same files
* ``mutate``   -- seeded mutation fuzzing of samples/ and every library
                  implementation, plus ``regress`` mutators that regenerate
                  past bugs with random parameters and check them
                  differentially (mechanical rewrites keep every call's
                  outcome) or against an independent fact

Usage::

    python tools/fuzz.py                  # all suites
    python tools/fuzz.py analyze paths    # selected suites
    python tools/fuzz.py mutate --iterations 20000 --seed 1234
    python tools/fuzz.py mutate --kinds regress --iterations 500
    python tools/fuzz.py --replay /tmp/quadfix-fuzz-crashes/analyze__0123456789ab.py

Exit status is 1 when any failure was found. ``--run`` is never fuzzed: it
imports and executes the program.
"""

from __future__ import annotations

import argparse
import random
import sys
import tempfile
import time
from pathlib import Path
from typing import TYPE_CHECKING

# Make the sibling ``fuzzkit`` package importable both when run as a script
# and when this file is loaded by path (e.g. from the test suite).
sys.path.insert(0, str(Path(__file__).resolve().parent))

from fuzzkit.campaign import KIND_WEIGHTS, fuzz_mutate, replay  # noqa: E402
from fuzzkit.fixed import fuzz_analyze, fuzz_paths  # noqa: E402

if TYPE_CHECKING:
    from collections.abc import Callable

    from fuzzkit.corpus import Failure

SUITES: dict[str, Callable[[Path, argparse.Namespace], list[Failure]]] = {
    "analyze": fuzz_analyze,
    "paths": fuzz_paths,
    "mutate": fuzz_mutate,
}
DEFAULT_CRASH_DIR = Path(tempfile.gettempdir()) / "quadfix-fuzz-crashes"  # outside the repo
SEED_BITS = 32


def _build_parser() -> argparse.ArgumentParser:
    """Build the command-line parser."""
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument(
        "suites",
        nargs="*",
        default=list(SUITES),
        help=f"suites to run: {', '.join(SUITES)} (default: all)",
    )
    parser.add_argument("--deep", type=int, default=50_000, help="nesting depth for deep payloads")
    mut = parser.add_argument_group("mutate suite")
    mut.add_argument("--iterations", type=int, default=2000, help="mutation cases (default: 2000)")
    mut.add_argument("--seed", type=int, default=None, help="RNG seed (default: random, printed)")
    mut.add_argument(
        "--time-budget", type=float, default=0, help="stop mutating after N seconds (0 = no limit)"
    )
    mut.add_argument(
        "--crash-dir",
        default=str(DEFAULT_CRASH_DIR),
        help=f"where failing inputs are saved (default: {DEFAULT_CRASH_DIR})",
    )
    mut.add_argument(
        "--kinds",
        default=",".join(KIND_WEIGHTS),
        help="comma-separated mutation families (default: all); 'regress' "
        "regenerates past bugs as targeted mutators",
    )
    mut.add_argument(
        "--replay", type=Path, metavar="FILE", help="re-run one saved failure and exit"
    )
    return parser


def _run_suites(args: argparse.Namespace) -> list[Failure]:
    """Run each selected suite in its own temp dir and print its failures."""
    # quadfix false positive: reports O(n^2) for the failure loop inside the suite loop, but each
    # suite prints only its own failures: one pass over all failures.
    total: list[Failure] = []
    with tempfile.TemporaryDirectory(prefix="quadfix_fuzz_") as tmp:
        for name in dict.fromkeys(args.suites):  # `paths paths` is one run
            workdir = Path(tmp) / name
            workdir.mkdir()
            started = time.monotonic()
            fails = SUITES[name](workdir, args)
            print(f"[{name}] {len(fails)} failure(s) in {time.monotonic() - started:.1f}s")
            for label, detail in fails:
                print(f"  {label}: {detail[:500]}")
            total.extend(fails)
    return total


def main(argv: list[str] | None = None) -> int:
    """Entry point; returns the process exit status."""
    parser = _build_parser()
    args = parser.parse_args(argv)
    if args.seed is None:
        args.seed = random.SystemRandom().randrange(2**SEED_BITS)
    if args.replay is not None:
        return replay(args.replay)
    unknown = [s for s in args.suites if s not in SUITES]
    if unknown:
        parser.error(f"unknown suite(s): {', '.join(unknown)}")
    kinds = [k for k in args.kinds.split(",") if k]
    bad_kinds = [k for k in kinds if k not in KIND_WEIGHTS]
    if bad_kinds:
        parser.error(f"unknown --kinds: {', '.join(bad_kinds)}")
    # a campaign of no cases would report success
    if not kinds:
        parser.error("--kinds names no mutation family")
    if args.iterations < 1:
        parser.error("--iterations must be at least 1")
    if not args.time_budget >= 0:  # NaN too
        parser.error("--time-budget must be 0 or more")
    total = _run_suites(args)
    print(f"TOTAL: {len(total)} failure(s)")
    return 1 if total else 0


if __name__ == "__main__":
    raise SystemExit(main())
