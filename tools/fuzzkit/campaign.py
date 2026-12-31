"""The seeded `mutate` campaign driver and crash replay."""

from __future__ import annotations

import functools
import json
import random
import re
import time
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

from .corpus import SLOW_SECONDS, Failure, _err, load_source_seeds
from .mutators import (
    crash_key,
    mutate_source,
    run_analyze_target,
    run_mechanical_target,
    save_crash,
)
from .regress import (
    COMMON_WEIGHT,
    MECHANICAL_SOURCES,
    REGRESSION_MUTATORS,
    SLOW_MUTATORS,
    run_regression,
)

if TYPE_CHECKING:
    import argparse
    from collections.abc import Callable

KIND_WEIGHTS = {"analyze": 6, "mechanical": 3, "regress": 4}
SEED_BITS = 32
ANALYZE, MECHANICAL, REGRESS = "analyze", "mechanical", "regress"
TARGET_SEP = "__"  # crash file name: <target>__<digest><ext>
USAGE_ERROR = 2
DETAIL_RE = re.compile(r"[:(\[{\n]")  # where a problem's text turns to this case's values


@dataclass
class _Case:
    """One generated input: bytes to save on failure and a check to run."""

    data: bytes
    target: str
    ext: str
    run: Callable[[], str | None]


class _Campaign:
    """Seed corpus plus case builders for one seeded `mutate` run."""

    def __init__(self, rng: random.Random, workdir: Path) -> None:
        self.rng = rng
        self.workdir = workdir
        self.seeds = load_source_seeds()
        self.regress_counts: dict[str, int] = {}

    def build(self, kind: str) -> _Case:
        """Build one case of the given mutation family."""
        return {
            REGRESS: self._regress_case,
            ANALYZE: self._analyze_case,
            MECHANICAL: self._mechanical_case,
        }[kind]()

    def _regress_case(self) -> _Case:
        names = sorted(REGRESSION_MUTATORS)
        weights = [1 if name in SLOW_MUTATORS else COMMON_WEIGHT for name in names]
        name = self.rng.choices(names, weights)[0]
        case_seed = self.rng.randrange(2**SEED_BITS)
        self.regress_counts[name] = self.regress_counts.get(name, 0) + 1
        data = json.dumps({"mutator": name, "case_seed": case_seed}).encode()
        return _Case(
            data, f"{REGRESS}-{name}", ".json", functools.partial(run_regression, name, case_seed)
        )

    def _analyze_case(self) -> _Case:
        data = mutate_source(self.rng, self.rng.choice(self.seeds), self.seeds)
        path = self.workdir / "case.py"
        path.write_bytes(data)
        return _Case(data, ANALYZE, ".py", functools.partial(run_analyze_target, path))

    def _mechanical_case(self) -> _Case:
        # generated: 17 of the 1156 seeds have a mechanical edit, and none has a queue_list one
        source = self.rng.choice(MECHANICAL_SOURCES)(self.rng)
        text = mutate_source(self.rng, source, self.seeds).decode("utf-8", errors="replace")
        return _Case(
            text.encode(), MECHANICAL, ".py", functools.partial(run_mechanical_target, text)
        )


def problem_key(problem: str) -> str:
    """The defect without the case's values: `edit p range 3..5 outside` -> `edit p range #..#
    outside`, so one defect is one finding and two defects are two."""
    return re.sub(r"\d+", "#", DETAIL_RE.split(problem, maxsplit=1)[0]).strip()


def _slow(started: float) -> str | None:
    """The finding for a call begun at *started*, or None when it was fast enough."""
    elapsed = time.monotonic() - started
    return f"slow: {elapsed:.1f}s" if elapsed > SLOW_SECONDS else None


def _execute(case: _Case) -> tuple[str | None, str | None]:
    """Run *case*; return `(problem, dedupe_key)` or `(None, None)`."""
    started = time.monotonic()
    try:
        problem = case.run()
        key = f"{case.target}:oracle:{problem_key(problem)}" if problem else None
    except Exception as exc:  # noqa: BLE001 - every escape is a finding
        problem, key = _err(exc), f"{case.target}:{crash_key(exc)}"
    if problem is None and (problem := _slow(started)):
        key = f"{case.target}:slow"
    return problem, key


def parse_kinds(spec: str) -> list[str]:
    kinds = [k for k in spec.split(",") if k]
    unknown = set(kinds) - set(KIND_WEIGHTS)
    if unknown:
        raise SystemExit(f"unknown --kinds: {', '.join(sorted(unknown))}")
    return kinds


def fuzz_mutate(workdir: Path, opts: argparse.Namespace) -> list[Failure]:
    """Run a seeded mutation campaign and return deduplicated failures."""
    rng = random.Random(opts.seed)  # seeded: runs reproduce from --seed
    campaign = _Campaign(rng, workdir)
    kinds = parse_kinds(opts.kinds)
    weights = [KIND_WEIGHTS[k] for k in kinds]
    counts = dict.fromkeys(kinds, 0)
    seen: dict[str, Failure] = {}
    deadline = time.monotonic() + opts.time_budget if opts.time_budget else None

    for i in range(opts.iterations):
        if deadline is not None and time.monotonic() > deadline:
            break
        kind = rng.choices(kinds, weights=weights)[0]
        counts[kind] += 1
        case = campaign.build(kind)
        problem, key = _execute(case)
        if problem is None or key is None or key in seen:
            continue
        saved = save_crash(Path(opts.crash_dir), case.target, case.ext, case.data)
        seen[key] = (
            f"mutate {key} (iter {i})",
            f"{problem}\n      replay: python tools/fuzz.py --replay {saved}",
        )

    breakdown = ", ".join(f"{k}={v}" for k, v in counts.items())
    print(f"  ran {sum(counts.values())} cases ({breakdown}) seed={opts.seed}")
    if campaign.regress_counts:
        detail = ", ".join(f"{k}={v}" for k, v in sorted(campaign.regress_counts.items()))
        print(f"  regression mutators: {detail}")
    return list(seen.values())


def _saved_check(path: Path) -> Callable[[], str | None] | None:
    """The check a saved crash file stands for, or None when it names no known one."""
    target = path.name.split(TARGET_SEP)[0]
    data = path.read_bytes()
    if target == ANALYZE:
        return functools.partial(run_analyze_target, path)
    if target == MECHANICAL:
        return functools.partial(run_mechanical_target, data.decode("utf-8", errors="replace"))
    if not target.startswith(f"{REGRESS}-"):
        return None

    case = json.loads(data)
    if not isinstance(case, dict) or case.get("mutator") not in REGRESSION_MUTATORS:
        return None
    return functools.partial(run_regression, case["mutator"], int(case["case_seed"]))


def replay(path: Path) -> int:
    """Re-run one saved crash file; an escape propagates with its traceback."""
    try:
        check = _saved_check(path)
    except (OSError, ValueError, KeyError, TypeError) as exc:  # missing or malformed file
        print(f"cannot replay {path}: {_err(exc)}")
        return USAGE_ERROR
    if check is None:
        print(f"unknown crash target in {path}")
        return USAGE_ERROR

    started = time.monotonic()
    problem = check() or _slow(started)
    print(f"oracle violation: {problem}" if problem else "no failure reproduced")
    return 1 if problem else 0
