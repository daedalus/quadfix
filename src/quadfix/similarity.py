"""Structural similarity to the library: which specs have an impl whose tree
looks like a given function's.

A function is the counts of its node types, its operators and each node's type
with its children's in order (the depth 1 Weisfeiler-Lehman subtree kernel); no
names, no literals, no comments. Depth 2 ranks no better on average and doubles
the index. Similarity is the cosine of the tf-idf weighted counts,
taken around the mean impl: what every function has (a body, a return) says
nothing about which one it is. A spec scores as its closest non-decoy impl. It
only orders identify()'s probes: the closest spec is wrong most of the time, so
it never backs a claim.

A wrong probe costs mostly the building of the spec's cases, so probe_values()
weighs a spec's similarity against its number of cases.

similarity.json holds every impl's counts, one impl per line; case_counts.json
every spec's number of cases. Regenerate both with `python tools/similarity_index.py` after editing
library.toml or a spec's cases; tests/test_similarity.py fails on a stale one.
"""

import json
import math
import zlib
from collections import Counter
from functools import cache, lru_cache
from pathlib import Path
from typing import NamedTuple

from .air import ts_function, ts_parse, ts_walk
from .specs import SPECS

__all__ = [
    "CASES_FILE",
    "INDEX_FILE",
    "case_lines",
    "index_lines",
    "probe_values",
    "spec_scores",
    "tree_features",
]

INDEX_FILE = Path(__file__).with_name("similarity.json")
CASES_FILE = Path(__file__).with_name("case_counts.json")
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
COMMENT = "comment"
# similarity as log-likelihood: +0.1 outweighs e^3 = 20 times the cases. Cross-validated on
# held-out library impls; 20 to 40 is flat
LIKELIHOOD_RATE = 30.0
MIN_SPREAD = 1e-9  # below it a vector is the mean itself: no direction to compare
FEATURE_BUCKETS = 36**3  # feature names are hashed: the index stays a third of the size


def _feature(name: str) -> str:
    """e.g. "block(return_statement)" -> "604b"; stable across runs, unlike hash()."""
    return format(zlib.crc32(name.encode()) % FEATURE_BUCKETS, "x")


def _is_feature(node) -> bool:
    """Named nodes and operators: not a comment, a bracket or a keyword."""
    return node.type in OPERATORS or (node.is_named and node.type != COMMENT)


def tree_features(node) -> dict[str, int]:
    """Hashed feature -> count, e.g. `a < 1` counts identifier, <, integer, comparison_operator
    and comparison_operator(identifier < integer) once each."""
    # quadfix false positive: reports O(n^2) for the children inside the walk, but each node is
    # one parent's child: one pass over the tree.
    names: Counter[str] = Counter()
    for x in ts_walk(node):
        if not _is_feature(x):
            continue

        names[x.type] += 1
        children = [child.type for child in x.children if _is_feature(child)]
        if children:
            names[f"{x.type}({' '.join(children)})"] += 1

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


def case_lines(specs) -> str:
    """The case-count file: {"spec": number of cases}, a line each."""
    lines = [f"{json.dumps(name)}:{spec.case_count()}" for name, spec in specs.items()]
    return "{\n" + ",\n".join(lines) + "\n}\n"


@lru_cache(maxsize=1)
def _case_counts() -> dict[str, int]:
    return json.loads(CASES_FILE.read_text(encoding="utf-8"))


@lru_cache(maxsize=1)
def _impl_counts() -> list[tuple[str, dict[str, int]]]:
    return list(json.loads(INDEX_FILE.read_text(encoding="utf-8")).values())


class _ArityIndex(NamedTuple):
    """The impls of one arity, as unit tf-idf vectors x with mean m."""

    specs: list[str]  # per impl
    idf: dict[str, float]
    postings: dict[str, list]  # feature -> (impl, weight)
    mean: dict[str, float]
    mean_sq: float  # m.m
    mean_dots: list[float]  # x.m per impl
    spreads: list[float]  # |x - m| per impl


@cache
def _arity_index(arity: int) -> _ArityIndex:
    # quadfix false positive: reports O(n^2), but each loop reads every impl's counts once: linear
    # in the index.
    impls = [(s, c) for s, c in _impl_counts() if s in SPECS and SPECS[s].arity == arity]
    seen = Counter(f for _spec, counts in impls for f in counts)
    idf = {f: math.log(1 + len(impls) / n) for f, n in seen.items()}

    vectors = [_weights(counts, idf) for _spec, counts in impls]
    postings = _postings(vectors, idf)

    mean = {f: math.fsum(w for _i, w in p) / len(impls) for f, p in postings.items()}
    mean_sq = math.fsum(m * m for m in mean.values())
    mean_dots = [_mean_dot(x, mean) for x in vectors]
    spreads = [_spread(dot, mean_sq) for dot in mean_dots]
    return _ArityIndex([s for s, _c in impls], idf, postings, mean, mean_sq, mean_dots, spreads)


def _postings(vectors: list[dict[str, float]], idf: dict[str, float]) -> dict[str, list]:
    postings: dict[str, list] = {f: [] for f in idf}
    for i, weights in enumerate(vectors):
        for f, w in weights.items():
            postings[f].append((i, w))
    return postings


def _mean_dot(weights: dict[str, float], mean: dict[str, float]) -> float:
    return math.fsum(w * mean[f] for f, w in weights.items())


def _spread(mean_dot: float, mean_sq: float) -> float:
    """|x - m| of a unit x; rounding can push the square of 0 below 0."""
    return math.sqrt(max(0.0, 1 - 2 * mean_dot + mean_sq))


def _weights(counts: dict[str, int], idf: dict[str, float]) -> dict[str, float]:
    """Unit-length log1p(count) * idf; features the index lacks are dropped."""
    raw = {f: math.log1p(n) * idf[f] for f, n in counts.items() if f in idf}
    norm = math.sqrt(sum(w * w for w in raw.values()))
    return {f: w / norm for f, w in raw.items()} if norm else {}


def spec_scores(counts: dict[str, int], arity: int) -> dict[str, float]:
    """Spec -> 0..1 similarity of its closest impl, e.g. {"nearest": 0.93, "window": 0.61}."""
    # quadfix false positive: reports O(n^2), but it runs over the postings of the function's
    # features: at most the fixed library index.
    index = _arity_index(arity)
    weights = _weights(counts, index.idf)
    if not weights:
        return dict.fromkeys(index.specs, 0.0)

    totals = [0.0] * len(index.specs)
    for f, w in weights.items():
        for i, x in index.postings[f]:
            totals[i] += w * x

    # (x - m).(t - m) = x.t - x.m - t.m + m.m, so the postings still skip the zeros
    mean_dot = _mean_dot(weights, index.mean)
    spread = _spread(mean_dot, index.mean_sq)
    shift = index.mean_sq - mean_dot
    best: dict[str, float] = {}
    for spec, total, dot, own in zip(
        index.specs, totals, index.mean_dots, index.spreads, strict=True
    ):
        scale = own * spread
        cosine = (total - dot + shift) / scale if scale > MIN_SPREAD else 0.0
        best[spec] = max((1 + cosine) / 2, best.get(spec, 0.0))
    return best


def probe_values(counts: dict[str, int], arity: int) -> dict[str, float]:
    """Spec -> log(likelihood / cost) of probing it: probing in falling order of this
    minimises the expected cost of the wrong probes before the right one."""
    cases = _case_counts()
    return {
        spec: LIKELIHOOD_RATE * score - math.log(max(1, cases.get(spec, 1)))
        for spec, score in spec_scores(counts, arity).items()
    }
