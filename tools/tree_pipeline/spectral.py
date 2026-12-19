#!/usr/bin/env python3
"""Spectral stage of the quadfix tree-analysis pipeline (numpy).

Stack one matrix per [[impl]] into a cube and decompose it:

  transition  parent node type x child node type counts
  depth       node type x enclosing-loop depth counts (0..3, 4 = deeper)

each raw and as log1p + unit norm (size removed). Per encoding: PCA explained
variance, |corr(PC, n_nodes)|, per-layer effective rank, HOSVD mode ranks for
90% energy, and slow-vs-fast LOO nearest-centroid accuracy on the top PCs
against the base rate and the one-feature baseline `loop_nest >= 2`.

Reads <out>/features.json (extract_features.py) for labels; writes
<out>/spectral.json. numpy comes with the `test` extra.

Usage:
    python3 spectral.py [--features DIR/features.json] [--repo REPO] [--out DIR]
"""

import argparse
import json
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"
MAX_DEPTH = 4
TOP_PCS = 10  # components the classifier sees
ENERGY = 0.9  # HOSVD / PCA rank threshold
SLOW = {"quadratic", "cubic+"}
FAST = {"linear", "constant"}
LOOP_TYPES = {
    "for_statement",
    "while_statement",
    "list_comprehension",
    "set_comprehension",
    "dictionary_comprehension",
    "generator_expression",
}

ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
ap.add_argument("--features", default=str(DEFAULT_OUT / "features.json"))
ap.add_argument("--repo", default=str(REPO_ROOT))
ap.add_argument("--out", default=str(DEFAULT_OUT))
A = ap.parse_args()

REPO = Path(A.repo).resolve()
OUT = Path(A.out)
sys.path.insert(0, str(REPO / "src"))
import tomllib  # noqa: E402

import numpy as np  # noqa: E402

from quadfix.air import ts_function, ts_parse, ts_walk  # noqa: E402

# quadfix false positive: reports O(n^2) for the module, but the nested comprehensions walk each
# impl's tree once: O(total nodes) over the fixed library corpus.
with open(REPO / "src" / "quadfix" / "library.toml", "rb") as fh:
    SRC = {e["name"]: e["src"] for e in tomllib.load(fh)["impl"]}
ROWS = [r for r in json.loads(Path(A.features).read_text())["rows"] if "cls" in r]
NAMES = [r["name"] for r in ROWS if r["name"] in SRC]
BY_NAME = {r["name"]: r for r in ROWS}
FNS = {n: ts_function(ts_parse(SRC[n])) for n in NAMES}
TYPES = sorted({x.type for f in FNS.values() for x in ts_walk(f) if x.is_named})
TYPE_INDEX = {t: i for i, t in enumerate(TYPES)}


# --- encodings: one matrix per impl -------------------------------------------
def transition(fn):
    """e.g. `for_statement -> block` adds 1 at [for_statement, block]."""
    m = np.zeros((len(TYPES), len(TYPES)))
    for x in ts_walk(fn):
        if not x.is_named:
            continue
        for c in x.named_children:
            m[TYPE_INDEX[x.type], TYPE_INDEX[c.type]] += 1
    return m


def depth(fn):
    """e.g. a `subscript` inside two loops adds 1 at [subscript, 2]."""
    # quadfix false positive: reports O(n^2) for the extend inside the while, but each node is
    # pushed once and popped once: O(nodes) in all.
    m = np.zeros((len(TYPES), MAX_DEPTH + 1))
    stack = [(fn, 0)]
    while stack:
        x, d = stack.pop()
        if x.is_named:
            m[TYPE_INDEX[x.type], min(d, MAX_DEPTH)] += 1
        inner = d + (x.type in LOOP_TYPES)
        stack.extend((c, inner) for c in x.children)
    return m


def unit_log(cube):
    cube = np.log1p(cube)
    return cube / np.linalg.norm(cube.reshape(len(cube), -1), axis=1)[:, None, None]


# --- decompositions -----------------------------------------------------------
def pca(x):
    """Scores and explained-variance ratios via the n x n Gram matrix."""
    xc = x - x.mean(0)
    w, u = np.linalg.eigh(xc @ xc.T)
    w, u = np.clip(w[::-1], 0, None), u[:, ::-1]
    return u * np.sqrt(w), w / w.sum()


def rank_for(ratios):
    return int(np.searchsorted(np.cumsum(ratios), ENERGY)) + 1


def hosvd_ranks(cube):
    """Per mode: components holding ENERGY of the unfolding's energy."""
    # quadfix false positive: reports O(n^2) for the numpy calls inside the loop, but the loop
    # runs over the cube's 3 modes: three eigendecompositions.
    ranks = []
    for mode in range(3):
        mu = np.moveaxis(cube, mode, 0).reshape(cube.shape[mode], -1)
        e = np.clip(np.linalg.eigvalsh(mu @ mu.T)[::-1], 0, None)
        ranks.append(rank_for(e / e.sum()))
    return ranks


def effective_rank(layer):
    s = np.linalg.svd(layer, compute_uv=False)
    return float(s.sum() ** 2 / (s**2).sum()) if s.sum() else 0.0


def loo_centroid(z, y):
    """Leave-one-out nearest-centroid accuracy of boolean labels y."""
    ok = 0
    for i in range(len(y)):
        keep = np.arange(len(y)) != i
        to_true = np.linalg.norm(z[i] - z[keep & y].mean(0))
        to_false = np.linalg.norm(z[i] - z[keep & ~y].mean(0))
        ok += (to_true < to_false) == y[i]
    return ok / len(y)


def report(cube, size, labelled, slow):
    # quadfix false positive: reports O(n^2) for the comprehensions, but one runs once per layer
    # (one SVD each) and the other over the first 3 components.
    z, ev = pca(cube.reshape(len(cube), -1))
    layer_rank = np.array([effective_rank(layer) for layer in cube])
    return {
        "shape": list(cube.shape),
        "explained": [round(float(v), 4) for v in ev[:5]],
        "pcs_for_90": rank_for(ev),
        "size_corr": [round(abs(float(np.corrcoef(z[:, k], size)[0, 1])), 3) for k in range(3)],
        "layer_rank_median": float(np.median(layer_rank)),
        "hosvd_ranks": hosvd_ranks(cube),
        "slow_fast_acc": round(loo_centroid(z[labelled, :TOP_PCS], slow), 3),
    }


def main():
    # quadfix false positive: reports O(n^2) for the encoding loop, but it runs over the 2
    # encodings, each one pass over the impls.
    size = np.array([BY_NAME[n]["n_nodes"] for n in NAMES], float)
    cls = [BY_NAME[n]["cls"] for n in NAMES]
    decoy = np.array([BY_NAME[n]["decoy"] for n in NAMES])
    labelled = np.isin(cls, list(SLOW | FAST)) & ~decoy
    slow = np.isin(cls, list(SLOW))[labelled]
    nest = np.array([BY_NAME[n]["loop_nest"] >= 2 for n in NAMES])[labelled]

    result = {
        "n_impls": len(NAMES),
        "n_types": len(TYPES),
        "n_labelled": int(labelled.sum()),
        "base_rate": round(float(max(slow.mean(), 1 - slow.mean())), 3),
        "loop_nest_acc": round(float((nest == slow).mean()), 3),
        "encodings": {},
    }
    for name, encode in (("transition", transition), ("depth", depth)):
        cube = np.stack([encode(FNS[n]) for n in NAMES])
        result["encodings"][f"{name}_raw"] = report(cube, size, labelled, slow)
        result["encodings"][f"{name}_unit"] = report(unit_log(cube), size, labelled, slow)
    (OUT / "spectral.json").write_text(json.dumps(result, indent=1))

    print(f"base rate {result['base_rate']}, loop_nest>=2 {result['loop_nest_acc']}")
    for name, r in result["encodings"].items():
        print(
            f"{name:16} acc {r['slow_fast_acc']}  PC1 size corr {r['size_corr'][0]}"
            f"  pcs@90% {r['pcs_for_90']}  hosvd {r['hosvd_ranks']}"
        )
    print(f"wrote {OUT / 'spectral.json'}")


main()
