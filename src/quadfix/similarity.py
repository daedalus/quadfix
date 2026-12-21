"""Structural similarity to the library: which specs have an impl whose tree
looks like a given function's.

A function is the counts of its parent>child node types and its operators; no
names, no literals. Similarity is the cosine of the tf-idf weighted counts, a
spec scores as its closest non-decoy impl. It only orders identify()'s probes:
the closest spec is wrong most of the time, so it never backs a claim.

similarity.json holds every impl's counts, one impl per line.
Regenerate it with `python tools/similarity_index.py` after editing
library.toml; tests/test_similarity.py fails on a stale one.
"""

import json
import math
import zlib
from collections import Counter
from functools import cache, lru_cache
from pathlib import Path

from .air import ts_function, ts_parse, ts_walk
from .specs import SPECS

__all__ = ["INDEX_FILE", "index_lines", "spec_scores", "tree_features"]

INDEX_FILE = Path(__file__).with_name("similarity.json")
OPERATORS = frozenset(
    [
        "<",
        ">",
        "<=",
        ">=",
        "==",
        "!=",
        "+",
        "-",
        "*",
        "/",
        "//",
        "%",
        "**",
        "&",
        "|",
        "^",
        "<<",
        ">>",
        "in",
        "and",
        "or",
        "not",
    ]
)
FEATURE_BUCKETS = 36**3  # feature names are hashed: the index stays a third of the size


def _feature(name: str) -> str:
    """e.g. "for_statement>block" -> "1c9e"; stable across runs, unlike hash()."""
    return format(zlib.crc32(name.encode()) % FEATURE_BUCKETS, "x")


def tree_features(node) -> dict[str, int]:
    """Hashed feature -> count, e.g. `a < b` counts comparison_operator>identifier twice and < once."""
    # quadfix false positive: reports O(n^2) for the children inside the walk, but each node is
    # one parent's child: one pass over the tree.
    names: Counter[str] = Counter()
    for x in ts_walk(node):
        if x.is_named:
            parent = x.type
            names.update([f"{parent}>{child.type}" for child in x.named_children])
        elif x.type in OPERATORS:
            names[x.type] += 1

    counts: Counter[str] = Counter()
    for name, n in names.items():
        counts[_feature(name)] += n
    return dict(sorted(counts.items()))


def index_lines(entries) -> str:
    """The index file for library.toml's [[impl]] tables: {"impl": ["spec", counts]}, a line each."""
    lines = [
        json.dumps(e["name"])
        + ":"
        + json.dumps(
            [e["spec"], tree_features(ts_function(ts_parse(e["src"])))], separators=(",", ":")
        )
        for e in entries
        if not e["decoy"]
    ]
    return "{\n" + ",\n".join(lines) + "\n}\n"


@lru_cache(maxsize=1)
def _impl_counts() -> list[tuple[str, dict[str, int]]]:
    return list(json.loads(INDEX_FILE.read_text(encoding="utf-8")).values())


@cache
def _arity_index(arity: int) -> tuple[list[str], dict[str, float], dict[str, list]]:
    """(spec per impl, idf per feature, (impl, weight) postings per feature) for one arity."""
    # quadfix false positive: reports O(n^2), but each loop reads every impl's counts once: linear
    # in the index.
    impls = [(s, c) for s, c in _impl_counts() if s in SPECS and SPECS[s].arity == arity]
    seen = Counter(f for _spec, counts in impls for f in counts)
    idf = {f: math.log(1 + len(impls) / n) for f, n in seen.items()}

    postings: dict[str, list] = {f: [] for f in idf}
    for i, (_spec, counts) in enumerate(impls):
        weights = _weights(counts, idf)
        for f, w in weights.items():
            postings[f].append((i, w))
    return [spec for spec, _counts in impls], idf, postings


def _weights(counts: dict[str, int], idf: dict[str, float]) -> dict[str, float]:
    """Unit-length log1p(count) * idf; features the index lacks are dropped."""
    raw = {f: math.log1p(n) * idf[f] for f, n in counts.items() if f in idf}
    norm = math.sqrt(sum(w * w for w in raw.values()))
    return {f: w / norm for f, w in raw.items()} if norm else {}


def spec_scores(counts: dict[str, int], arity: int) -> dict[str, float]:
    """Spec -> 0..1 similarity of its closest impl, e.g. {"nearest": 0.93, "window": 0.61}."""
    # quadfix false positive: reports O(n^2), but it runs over the postings of the function's
    # features: at most the fixed library index.
    specs, idf, postings = _arity_index(arity)
    totals = [0.0] * len(specs)
    for f, w in _weights(counts, idf).items():
        for i, x in postings[f]:
            totals[i] += w * x

    best: dict[str, float] = {}
    for spec, total in zip(specs, totals, strict=True):
        best[spec] = max(total, best.get(spec, 0.0))
    return best
