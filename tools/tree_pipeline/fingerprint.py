#!/usr/bin/env python3
"""Depth-fingerprint stage of the quadfix tree-analysis pipeline.

Fingerprint every [[impl]] in library.toml as node type x enclosing-loop depth
counts (log1p, unit norm), then:

  pairs      impl pairs closer than --threshold (cosine distance), by kind:
             cross-spec (one template reused), decoy-sibling, same-spec
  clusters   connected components of the non-decoy near-duplicate graph
  check      masked-token similarity of the closest pairs vs seeded random
             pairs: an independent check that close fingerprints mean close code
  coverage   (--coverage) CEGIS over SKETCHES for every spec in a cross-spec
             cluster: which template groups a sketch covers, which it misses

Static except --coverage, which runs CEGIS (oracles and sketch candidates,
never the impls). Pure Python: no numpy.

Usage:
    python3 fingerprint.py [--repo REPO] [--out DIR] [--threshold T] [--coverage]
"""

import argparse
import builtins
import difflib
import io
import json
import keyword
import math
import random
import sys
import tempfile
import tokenize
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"
DEFAULT_THRESHOLD = 0.02  # cosine distance; ~0.1% quantile of all pairs
MAX_DEPTH = 4  # depths 0..3, 4 = "4 or deeper"
CHECK_PAIRS = 200  # pairs in the independent token-similarity check
SEED = 0

# statements and comprehensions both loop: `[x in b for x in a]` nests like two fors
LOOP_TYPES = {
    "for_statement",
    "while_statement",
    "list_comprehension",
    "set_comprehension",
    "dictionary_comprehension",
    "generator_expression",
}
SKIP_TOKENS = {tokenize.NL, tokenize.NEWLINE, tokenize.INDENT, tokenize.DEDENT, tokenize.COMMENT}
UNSOLVED = "-"


# --- fingerprint: {(type, depth): log1p(count)}, unit norm --------------------
def fingerprint(src: str) -> dict:
    """e.g. a `subscript` inside two loops counts at ("subscript", 2)."""
    # quadfix false positive: reports O(n^2) for the child extend inside the stack loop, but each
    # node is pushed once: one pass over the tree.
    from quadfix.air import ts_function, ts_parse

    counts = Counter()
    stack = [(ts_function(ts_parse(src)), 0)]
    while stack:
        node, depth = stack.pop()
        if node.is_named:
            counts[(node.type, min(depth, MAX_DEPTH))] += 1
        inner = depth + (node.type in LOOP_TYPES)
        stack.extend((c, inner) for c in node.children)
    vec = {k: math.log1p(v) for k, v in counts.items()}
    norm = math.sqrt(sum(v * v for v in vec.values()))
    return {k: v / norm for k, v in vec.items()}


def distance(a: dict, b: dict) -> float:
    """Cosine distance of two unit-norm sparse vectors, clamped at 0: identical
    fingerprints round to -2e-16 otherwise."""
    small, big = (a, b) if len(a) < len(b) else (b, a)
    return max(0.0, 1.0 - sum(v * big.get(k, 0.0) for k, v in small.items()))


def kind(x: dict, y: dict) -> str:
    if x["spec"] != y["spec"]:
        return "cross-spec"
    return "decoy-sibling" if x["decoy"] or y["decoy"] else "same-spec"


# --- independent check: masked-token similarity -------------------------------
BUILTIN_NAMES = set(dir(builtins)) | set(keyword.kwlist)


def masked_tokens(src: str) -> list:
    """Token stream with user identifiers masked: `total += x` -> ID += ID."""
    out = []
    for t in tokenize.generate_tokens(io.StringIO(src).readline):
        if t.type in SKIP_TOKENS:
            continue
        masked = t.type == tokenize.NAME and t.string not in BUILTIN_NAMES
        out.append("ID" if masked else t.string)
    return out


def token_similarity(a: list, b: list) -> float:
    return difflib.SequenceMatcher(None, a, b, autojunk=False).ratio()


def median(xs: list) -> float:
    s = sorted(xs)
    return (s[len(s) // 2] + s[(len(s) - 1) // 2]) / 2 if s else 0.0


# --- clusters: union-find over the non-decoy near-duplicate pairs -------------
def clusters(rows: list, pairs: list) -> list:
    parent = {r["name"]: r["name"] for r in rows if not r["decoy"]}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for p in pairs:
        if p["a"] in parent and p["b"] in parent:  # decoys stay out of every cluster
            parent[find(p["a"])] = find(p["b"])
    groups = defaultdict(list)
    for name in parent:
        groups[find(name)].append(name)
    spec = {r["name"]: r["spec"] for r in rows}
    found = [
        {"members": sorted(g), "specs": sorted({spec[n] for n in g})}
        for g in groups.values()
        if len(g) > 1
    ]
    return sorted(found, key=lambda c: (-len(c["members"]), c["members"]))


# --- coverage: which sketches solve each clustered spec -----------------------
def coverage(specs: list) -> dict:
    # quadfix false positive: reports O(n^2), and it is specs x sketch candidates, but the
    # candidates are the fixed SKETCHES and it runs once, offline.
    from quadfix.cegis import SKETCHES, cegis
    from quadfix.specs import SPECS

    solved = {}
    for name in specs:
        result = cegis(SPECS[name], SKETCHES)
        solved[name] = sorted({s.sketch for s in result.solutions}) or [UNSOLVED]
    return solved


def coverage_tag(cluster: dict, solved: dict) -> str:
    hits = sum(solved[s] != [UNSOLVED] for s in cluster["specs"])
    if hits == len(cluster["specs"]):
        return "all"
    return "none" if hits == 0 else "partial"


def near_pairs(rows: list, threshold: float = DEFAULT_THRESHOLD) -> tuple[list, int]:
    """Every pair once; keep only the near ones (memory stays O(near pairs))."""
    # quadfix false positive: reports O(n^2), and it is all pairs, but over the library's
    # ~900 impls it runs once in ~1 s; a cutoff this tight has no exact sub-quadratic index.
    near, n_pairs = [], 0
    for i, x in enumerate(rows):
        for y in rows[i + 1 :]:
            n_pairs += 1
            d = distance(x["fp"], y["fp"])
            if d < threshold:
                near.append({"a": x["name"], "b": y["name"], "d": d, "kind": kind(x, y)})
    near.sort(key=lambda p: (p["d"], p["a"], p["b"]))
    return near, n_pairs


def token_check(near: list, src: dict) -> dict:
    """Median masked-token similarity: closest pairs vs seeded random pairs."""
    tokens = {n: masked_tokens(s) for n, s in src.items()}
    rng = random.Random(SEED)
    names = sorted(src)
    close = [token_similarity(tokens[p["a"]], tokens[p["b"]]) for p in near[:CHECK_PAIRS]]
    rand = [
        token_similarity(tokens[a], tokens[b])
        for a, b in (rng.sample(names, 2) for _ in range(CHECK_PAIRS))
    ]
    return {"close_median": median(close), "random_median": median(rand)}


def add_coverage(cross: list) -> None:
    """Annotate each cross-spec cluster with the sketches solving its specs."""
    solved = coverage(sorted({s for c in cross for s in c["specs"]}))
    for c in cross:
        c["coverage"] = {s: solved[s] for s in c["specs"]}
        c["covered"] = coverage_tag(c, solved)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    ap.add_argument("--threshold", type=float, default=DEFAULT_THRESHOLD)
    ap.add_argument("--coverage", action="store_true", help="run CEGIS on clustered specs")
    A = ap.parse_args()

    REPO = Path(A.repo).resolve()
    OUT = Path(A.out)
    OUT.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(REPO / "src"))

    with open(REPO / "src" / "quadfix" / "library.toml", "rb") as fh:
        IMPLS = tomllib.load(fh)["impl"]

    rows = [
        {"name": e["name"], "spec": e["spec"], "decoy": e["decoy"], "fp": fingerprint(e["src"])}
        for e in IMPLS
    ]
    near, n_pairs = near_pairs(rows, A.threshold)
    groups = clusters(rows, near)
    cross = [c for c in groups if len(c["specs"]) > 1]
    if A.coverage:
        add_coverage(cross)

    # control first (Rule 19): an impl against itself is at distance 0
    result = {
        "threshold": A.threshold,
        "n_impls": len(rows),
        "n_pairs": n_pairs,
        "self_distance_max": max(distance(r["fp"], r["fp"]) for r in rows),
        "check": token_check(near, {e["name"]: e["src"] for e in IMPLS}),
        "kinds": dict(Counter(p["kind"] for p in near)),
        "pairs": near,
        "clusters": groups,
    }
    (OUT / "fingerprints.json").write_text(json.dumps(result, indent=1))

    check = result["check"]
    print(f"pairs {n_pairs}, near (d<{A.threshold}): {len(near)} {result['kinds']}")
    print(
        f"token similarity: close {check['close_median']:.2f} vs random {check['random_median']:.2f}"
    )
    print(f"clusters {len(groups)}, cross-spec {len(cross)}")
    if A.coverage:
        print(f"coverage: {dict(Counter(c['covered'] for c in cross))}")
    print(f"wrote {OUT / 'fingerprints.json'}")


if __name__ == "__main__":
    main()
