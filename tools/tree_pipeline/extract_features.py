#!/usr/bin/env python3
"""Stage 2 of the quadfix tree-analysis pipeline.

Extract the tree-sitter parse tree of every [[impl]] function in the repo's
library.toml and compute structural features + AIR bounds, using the repo's
OWN machinery (air.ts_parse / AIRExtractor / normalized_hash), so labels always
match what quadfix itself computes. Purely static: impl code is never executed.

Usage:
    python3 extract_features.py [--repo REPO] [--out DIR]

Writes <out>/features.json:
    meta            repo url, HEAD sha + subject, dirty flag
    n_impls/ok/err  parse counts
    rows[]          one record per impl: spec, name, decoy, features, air_bound,
                    cls (factor-parsed complexity class), raw/norm tree hashes
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"


def git(*args, repo=REPO_ROOT):
    try:
        return subprocess.run(
            ["git", "-C", str(repo), *args], capture_output=True, text=True, check=True
        ).stdout.strip()
    except (subprocess.CalledProcessError, OSError):
        return None


# --- token vocabulary for structural idioms -----------------------------------
COMP_OPS = {"<", ">", "<=", ">=", "==", "!="}
BIN_OPS = {"+", "-", "*", "//", "/", "%", "**", "&", "|", "^", "<<", ">>"}
POP_NAMES = {"pop", "popleft", "heappop", "remove", "discard", "heapreplace"}
PUSH_NAMES = {"append", "appendleft", "add", "heappush", "push"}


def depth_of(node) -> int:
    # quadfix false positive: reports O(n^2), but each node is pushed and popped once.
    best = 0
    stack = [(node, 0)]
    while stack:
        n, d = stack.pop()
        best = max(best, d)
        for c in n.children:
            if c.is_named:
                stack.append((c, d + 1))
    return best


def loop_nest(loops) -> int:
    """Max structural nesting depth among the given loop nodes."""
    # quadfix false positive: reports O(n^2), but the inner walk is one loop's ancestor chain:
    # loops x depth^2 at worst (tree-sitter finds a parent from the root), and depth is small.
    best = 0
    for node in loops:
        d = 1
        p = node.parent
        while p is not None:
            if p.type in ("for_statement", "while_statement", "for_in_clause"):
                d += 1
            p = p.parent
        best = max(best, d)
    return best


LOOP_TYPES = ("for_statement", "while_statement", "for_in_clause")
FOR_TYPES = ("for_statement", "for_in_clause")


def count_tokens(root):
    """Node-type, comparison, binary-operator and call-name counters under root."""
    # quadfix false positive: reports O(n*root), but each node's children are read once, by that
    # node.
    from quadfix.air import ts_text, ts_walk

    types, comps, bins, calls = Counter(), Counter(), Counter(), Counter()
    for n in ts_walk(root):
        if not n.is_named:
            continue
        types[n.type] += 1
        if n.type == "comparison_operator":
            comps.update(t for t in map(ts_text, n.children) if t in COMP_OPS)
        elif n.type == "binary_operator":
            op = n.child_by_field_name("operator")
            if op is not None and ts_text(op) in BIN_OPS:
                bins[ts_text(op)] += 1
        elif n.type == "call":
            f = n.child_by_field_name("function")
            if f is not None:
                calls[ts_text(f)] += 1
    return types, comps, bins, calls


def calls_pop(body) -> bool:
    """True if body calls a pop-like method, e.g. `stack.pop()`."""
    from quadfix.air import ts_text, ts_walk

    for n in ts_walk(body):
        if n.type != "call":
            continue
        f = n.child_by_field_name("function")
        if (
            f is not None
            and f.type == "attribute"
            and ts_text(f.child_by_field_name("attribute")) in POP_NAMES
        ):
            return True
    return False


def count_amortized(while_loops) -> int:
    """While loops whose body calls a pop-like method (amortized O(1) per pop)."""
    bodies = (w.child_by_field_name("body") for w in while_loops)
    return sum(1 for body in bodies if body is not None and calls_pop(body))


def aux_flags(calls, src: str) -> dict:
    """Which auxiliary containers the function uses."""
    return {
        "uses_stackish": any(c.endswith(".append") or c.endswith(".pop") for c in calls),
        "uses_deque": "deque" in calls or any(c.endswith(".popleft") for c in calls),
        "uses_heap": "heapq.heappush" in calls or "heapq.heappop" in calls,
        "uses_set": any("set" in c for c in calls) or "set(" in src,
        "uses_dict": "dict" in calls or "defaultdict" in calls or "Counter(" in src,
    }


def features(src: str) -> dict:
    from quadfix.air import (
        AIRExtractor,
        normalized_hash,
        raw_hash,
        ts_function,
        ts_parse,
        ts_walk,
    )

    tree = ts_parse(src)
    fn = ts_function(tree)
    root = tree.root_node

    types, comps, bins, calls = count_tokens(root)

    loops = [n for n in ts_walk(root) if n.type in LOOP_TYPES]
    for_loops = [n for n in loops if n.type in FOR_TYPES]
    while_loops = [n for n in loops if n.type == "while_statement"]

    air = AIRExtractor(fn).run()

    return {
        "n_nodes": sum(types.values()),
        "max_depth": depth_of(fn),
        "n_loops": len(loops),
        "n_for": len(for_loops),
        "n_while": len(while_loops),
        "loop_nest": loop_nest(loops),
        "n_amortized_while": count_amortized(while_loops),
        "n_if": types["if_statement"],
        "n_comprehensions": types["list_comprehension"]
        + types["set_comprehension"]
        + types["dictionary_comprehension"]
        + types["generator_expression"],
        "n_calls": sum(calls.values()),
        "n_distinct_types": len(types),
        "comps": dict(comps),
        "bins": dict(bins),
        "calls": dict(calls),
        "types": dict(types),
        "aux": aux_flags(calls, src),
        "n_push": sum(v for k, v in calls.items() if k.split(".")[-1] in PUSH_NAMES),
        "n_pop": sum(v for k, v in calls.items() if k.split(".")[-1] in POP_NAMES),
        "air_bound": air.bound,
        "air_naive_bound": air.naive_bound,
        "air_loops": len(air.loops),
        "air_amortized": sum(1 for lp in air.loops if lp["amortized"]),
        "air_evidence": air.evidence,
        "air_tags": air.tags,
        "raw_hash": raw_hash(src),
        "norm_hash": normalized_hash(src),
    }


QUADRATIC, CUBIC = 2, 3  # powers of n; CUBIC and up share one class


def classify_bound(bound: str) -> str:
    """Factor-parse an AIR bound string; no substring matching.

    O(a)/O(y)/O(M)        -> parametric   (loop bounded by a scalar parameter)
    O(n*k)/O(n*capacity)  -> n-param      (sequence param times another parameter)
    O(n^2), O(n^3), O(n), O(1), O(n log n) -> the obvious classes
    O(2^n), O(n*2^k)      -> exponential
    """
    b = bound.replace(" ", "")
    inner = b[2:-1] if b.startswith("O(") and b.endswith(")") else b
    if inner in ("", "1"):
        return "constant"
    if inner == "nlogn":
        return "linearithmic"
    factors = inner.split("*")
    if re.search(r"\^[^\d]", inner):  # 2^n, 2^k
        return "exponential"
    # the log rides on the last factor: O(n^2 log n) -> "n^2logn"
    power = max((int(p) for p in re.findall(r"\bn\^(\d+)", inner)), default=1)
    if power >= CUBIC:
        return "cubic+"
    if power == QUADRATIC:
        return "quadratic"
    if "n" in factors:
        return "linear" if factors == ["n"] else "n-param"
    return "parametric"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(REPO_ROOT), help="path to the quadfix clone")
    ap.add_argument("--out", default=str(DEFAULT_OUT), help="output directory")
    A = ap.parse_args()

    REPO = Path(A.repo).resolve()
    OUT = Path(A.out)
    OUT.mkdir(parents=True, exist_ok=True)

    sys.path.insert(0, str(REPO / "src"))

    LIB = REPO / "src" / "quadfix" / "library.toml"

    META = {
        "repo_url": git("remote", "get-url", "origin", repo=REPO),
        "head": git("rev-parse", "HEAD", repo=REPO),
        "head_subject": git("log", "-1", "--format=%s", repo=REPO),
        "dirty": bool(git("status", "--porcelain", repo=REPO)),
        "library_path": str(LIB),
    }

    with open(LIB, "rb") as fh:
        impls = tomllib.load(fh)["impl"]

    rows = []
    errors = []
    for e in impls:
        try:
            f = features(e["src"])
            f.update(name=e["name"], spec=e["spec"], decoy=e["decoy"])
            f["cls"] = classify_bound(f["air_bound"])
            rows.append(f)
        except Exception as exc:  # noqa: BLE001
            errors.append((e["name"], repr(exc)))

    out = {
        "meta": META,
        "n_impls": len(impls),
        "n_ok": len(rows),
        "n_errors": len(errors),
        "errors": errors,
        "rows": rows,
    }
    (OUT / "features.json").write_text(json.dumps(out, indent=1))

    print(
        f"repo {META['repo_url']} @ {META['head'][:8] if META['head'] else '?'}"
        f"{(' [' + META['head_subject'] + ']') if META['head_subject'] else ''}"
        f"{' DIRTY' if META['dirty'] else ''}"
    )
    print(f"parsed {len(rows)}/{len(impls)} impls; errors: {len(errors)}")
    for name, err in errors[:10]:
        print("ERR", name, err)

    # ---- quick aggregate view ----------------------------------------------------
    bc = Counter((r["decoy"], r["cls"]) for r in rows)
    print("\n(decoy, class) -> count")
    for k in sorted(bc):
        print(f"  {k}: {bc[k]}")

    nest = Counter((r["loop_nest"], r["cls"]) for r in rows)
    print("\nloop_nest x class:")
    for k in sorted(nest):
        print(f"  nest={k[0]} {k[1]}: {nest[k]}")

    by_spec = {}
    for r in rows:
        by_spec.setdefault(r["spec"], []).append(r)
    multi = sum(1 for rs in by_spec.values() if len({r["cls"] for r in rs if not r["decoy"]}) > 1)
    print(f"\nspecs whose non-decoy impls span >1 complexity class: {multi}/{len(by_spec)}")

    uniq_norm = len({r["norm_hash"] for r in rows})
    print(f"distinct normalized trees: {uniq_norm}/{len(rows)}")
    print(f"wrote {OUT / 'features.json'}")


if __name__ == "__main__":
    main()
