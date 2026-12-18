"""Shared payloads, constants and helpers for the quadfix fuzzer."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

SLOW_SECONDS = 5.0  # one analysis call slower than this is a finding
MAX_SEED_BYTES = 200_000  # skip larger files when loading the seed corpus
STATIC_BUDGET = 3_000_000  # --budget default; unused by static analysis

# Repository root (tools/fuzzkit/corpus.py -> repo).
REPO = Path(__file__).resolve().parent.parent.parent

# Run from a checkout without `pip install -e .`: import quadfix from src/.
if str(REPO / "src") not in sys.path:
    sys.path.insert(0, str(REPO / "src"))

Failure = tuple[str, str]


def _err(exc: BaseException) -> str:
    return f"{type(exc).__name__}: {str(exc)[:120]}"


def static_opts() -> argparse.Namespace:
    """`quadfix analyze` options for static analysis only: never imports user code."""
    return argparse.Namespace(
        function=None,
        run=False,
        rewrite=None,
        input_gen=None,
        sizes=[50, 100, 200],
        time_sizes=[500, 1000, 2000, 4000],
        budget=STATIC_BUDGET,
    )


SAMPLE_PY = """\
def dedupe(xs):
    out = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out


def count(n):
    total = 0
    i = 0
    while i < n:
        total += i
        i += 1
    return total
"""


def source_payloads(depth: int) -> dict[str, bytes]:
    """Fixed adversarial Python sources: encodings, line endings, nesting, size."""
    return {
        "empty": b"",
        "nul": b"\x00\x00def f(a):\n    for x in a:\n        pass\x00\n",
        "invalid_utf8": b"\xff\xfe\xfa def f(a): pass\n",
        "utf8_bom": b"\xef\xbb\xbf" + SAMPLE_PY.encode(),
        "crlf": SAMPLE_PY.replace("\n", "\r\n").encode(),
        "lone_cr": SAMPLE_PY.replace("\n", "\r").encode(),
        "form_feed": SAMPLE_PY.replace("\n\n\n", "\n\f\n").encode(),
        "tabs": SAMPLE_PY.replace("    ", "\t").encode(),
        "unclosed": b"def f(a, b\n    for x in a:\n        while (\n",
        "deep_parens": b"x = " + b"(" * depth + b"1" + b")" * depth + b"\n",
        "deep_loops": "".join(
            "    " * i + f"for x{i} in a:\n" for i in range(min(depth, 90))
        ).encode()
        + b"    " * min(depth, 90)
        + b"pass\n",
        "deep_loops_in_def": b"def f(a):\n"
        + "".join("    " * (i + 1) + f"for x{i} in a:\n" for i in range(min(depth, 90))).encode()
        + b"    " * (min(depth, 90) + 1)
        + b"pass\n",
        "long_chain": b"def f(a):\n    for x in a:\n        y = "
        + b" + ".join([b"x"] * 3000)
        + b"\n",
        "long_params": b"def f("
        + b",".join(b"a%d" % i for i in range(20_000))
        + b"):\n    for x in a0:\n        pass\n",
        "many_funcs": b"".join(
            b"def f%d(a):\n    for x in a:\n        if x in a:\n            pass\n" % i
            for i in range(2000)
        ),
        "unicode_names": "def ф(а):\n    for б in а:\n        if б in а:\n            pass\n".encode(),
        "suppression": b"def f(a):  # quadfix false positive: test\n    for x in a:\n"
        b"        if x in a:\n            pass\n",
        "lambda_loops": b"f = lambda a: [x for x in a if x in a]\n",
        "async": b"async def f(a):\n    async for x in a:\n        await g(x in a)\n",
        "match": b"def f(a):\n    for x in a:\n        match x:\n            case [*r]:\n"
        b"                r.pop(0)\n",
        "walrus_while": b"def f(a):\n    while (n := len(a)) > 0:\n        a.pop(0)\n",
        "nested_class": b"class A:\n    class B:\n        def m(self, a):\n"
        b"            for x in a:\n                a.index(x)\n",
    }


def load_source_seeds() -> list[str]:
    """Seed corpus: samples/ plus every library implementation (fast, slow, decoy)."""
    from quadfix.library import LIBRARY_SOURCES

    seeds = [src for _name, _spec, _decoy, src in LIBRARY_SOURCES]
    for path in sorted((REPO / "samples").glob("*.py")):
        if path.stat().st_size > MAX_SEED_BYTES:
            continue
        seeds.append(path.read_text(encoding="utf-8"))
    return seeds or [SAMPLE_PY]
