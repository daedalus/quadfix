#!/usr/bin/env python3
"""Rewrite src/quadfix/similarity.json and case_counts.json (see quadfix/similarity.py).

Usage: python tools/similarity_index.py
"""

import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from quadfix.library import LIBRARY_FILE  # noqa: E402
from quadfix.similarity import CASES_FILE, INDEX_FILE, case_lines, index_lines  # noqa: E402
from quadfix.specs import SPECS  # noqa: E402


def main() -> None:
    with open(LIBRARY_FILE, "rb") as fh:
        text = index_lines(tomllib.load(fh)["impl"])
    INDEX_FILE.write_text(text, encoding="utf-8")
    print(f"wrote {INDEX_FILE} ({len(text) // 1024} KB)")

    CASES_FILE.write_text(case_lines(SPECS), encoding="utf-8")
    print(f"wrote {CASES_FILE}")


if __name__ == "__main__":
    main()
