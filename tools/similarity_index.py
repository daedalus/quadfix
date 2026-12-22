#!/usr/bin/env python3
"""Rewrite src/quadfix/similarity.json from library.toml (see quadfix/similarity.py).

Usage: python tools/similarity_index.py
"""

import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from quadfix.library import LIBRARY_FILE  # noqa: E402
from quadfix.similarity import INDEX_FILE, index_lines  # noqa: E402


def main() -> None:
    with open(LIBRARY_FILE, "rb") as fh:
        text = index_lines(tomllib.load(fh)["impl"])
    INDEX_FILE.write_text(text, encoding="utf-8")
    print(f"wrote {INDEX_FILE} ({len(text) // 1024} KB)")


if __name__ == "__main__":
    main()
