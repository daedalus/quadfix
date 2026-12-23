#!/usr/bin/env python3
"""The test files of one CI shard, one per line: the demo files in shard 1, the others
dealt out in turn, so a new test file needs no edit here.

Usage: python tools/ci_shard.py INDEX TOTAL   (INDEX from 1, TOTAL at least 2)
"""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# about a third of the suite's time: they run the demo, one to four minutes each time
DEMO_FILES = ("tests/test_acl.py", "tests/test_integration.py", "tests/test_pipeline.py")
MIN_SHARDS = 2


def shard_files(index: int, total: int) -> list[str]:
    if index == 1:
        return list(DEMO_FILES)
    files = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "tests").rglob("test_*.py"))
    others = [f for f in files if f not in DEMO_FILES]
    return others[index - MIN_SHARDS :: total - 1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int)
    parser.add_argument("total", type=int)
    args = parser.parse_args()
    if args.total < MIN_SHARDS or not 1 <= args.index <= args.total:
        parser.error(f"no shard {args.index} of {args.total}")
    print("\n".join(shard_files(args.index, args.total)))


if __name__ == "__main__":
    main()
