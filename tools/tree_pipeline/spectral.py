#!/usr/bin/env python3
"""Spectral stage of the quadfix tree-analysis pipeline (numpy).

Stack one matrix per [[impl]] into a cube and decompose it:

  transition  parent node type x child node type counts
  depth       node type x enclosing-loop depth counts (0..3, 4 = deeper)

each raw and as log1p + unit norm (size removed). Per encoding: PCA explained
variance, |corr(PC, n_nodes)|, per-layer effective rank, HOSVD mode ranks for
90% energy, and slow-vs-fast LOO nearest-centroid accuracy on the top PCs
against the base rate and the one-feature baseline `loop_nest >= 2`.

Transposed (`transposed` block): node types as samples. PCA of the
type x (impl, column) unfolding, the types at each end of PC1/PC2, the most
similar type pairs (cosine; types under MIN_USE of nodes left out), the cube's
last mode as samples (explained variance; cosine matrix when small), and the
slow-vs-fast accuracy after reducing the type axis to k components.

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
TOP_TYPES = 6  # types listed at each end of a type PC
SIMILAR_PAIRS = 8  # most similar type pairs reported
TYPE_COMPONENTS = (2, 5, 10, 20)  # type-axis reductions tried
SMALL_MODE = 8  # last modes up to this size get their full cosine matrix
MIN_USE = 0.01  # share of nodes a type needs to enter the pairs: rare types match by chance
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

with open(REPO / "src" / "quadfix" / "library.toml", "rb") as fh:
    SRC = {e["name"]: e["src"] for e in tomllib.load(fh)["impl"]}
ROWS = [r for r in json.loads(Path(A.features).read_text())["rows"] if "cls" in r]
NAMES = [r["name"] for r in ROWS if r["name"] in SRC]
BY_NAME = {r["name"]: r for r in ROWS}
# quadfix false positive: reports O(n^2) for the nested comprehensions, but TYPES walks each
# impl's tree once: one pass over all nodes.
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
    # quadfix false positive: reports O(n^2) for the child extend inside the stack loop, but each
    # node is pushed once: one pass over the tree.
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
    # quadfix false positive: reports O(n^2), but the loop runs over the cube's 3 modes.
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
    # quadfix false positive: reports O(n^2), but the size_corr loop runs over 3 components.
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


# --- transposed: node types as samples ----------------------------------------
def cosine_rows(x):
    """Row-by-row cosine; an all-zero row (e.g. an empty depth level) gives 0, not NaN."""
    norm = np.linalg.norm(x, axis=1)
    unit = np.divide(x, norm[:, None], out=np.zeros_like(x), where=norm[:, None] > 0)
    return unit @ unit.T


def type_ends(scores):
    """e.g. {"high": ["call", ...], "low": ["parameters", ...]} along one type PC."""
    order = np.argsort(scores)
    return {
        "high": [TYPES[i] for i in order[::-1][:TOP_TYPES]],
        "low": [TYPES[i] for i in order[:TOP_TYPES]],
    }


def similar_types(x):
    """Top type pairs by cosine, e.g. [1.0, "function_definition", "parameters"]."""
    use = x.sum(1)
    kept = np.flatnonzero(use >= MIN_USE * use.sum())
    cos = cosine_rows(x[kept])
    i, j = np.triu_indices(len(kept), 1)
    top = np.argsort(-cos[i, j], kind="stable")[:SIMILAR_PAIRS]
    return [[round(float(cos[i[k], j[k]]), 3), TYPES[kept[i[k]]], TYPES[kept[j[k]]]] for k in top]


def type_reduced_acc(cube, x1, labelled, slow):
    """Slow-vs-fast accuracy after projecting the type axis on its top k components."""
    # quadfix false positive: reports O(n^2), but the loop runs over the 4 TYPE_COMPONENTS.
    u = np.linalg.svd(x1 - x1.mean(0), full_matrices=False)[0]
    acc = {}
    for k in TYPE_COMPONENTS:
        z = pca(np.einsum("tk,ntb->nkb", u[:, :k], cube).reshape(len(cube), -1))[0]
        acc[str(k)] = round(loo_centroid(z[labelled, :TOP_PCS], slow), 3)
    return acc


def transposed(cube, labelled, slow):
    x1 = np.moveaxis(cube, 1, 0).reshape(cube.shape[1], -1)  # types x (impl, column)
    z1, ev1 = pca(x1)
    x2 = np.moveaxis(cube, 2, 0).reshape(cube.shape[2], -1)  # last mode x (impl, type)
    result = {
        "types_explained": [round(float(v), 4) for v in ev1[:5]],
        "types_pcs_for_90": rank_for(ev1),
        "type_pc1": type_ends(z1[:, 0]),
        "type_pc2": type_ends(z1[:, 1]),
        "similar_types": similar_types(x1),
        "last_mode_explained": [round(float(v), 4) for v in pca(x2)[1][:5]],
        "type_reduced_acc": type_reduced_acc(cube, x1, labelled, slow),
    }
    if cube.shape[2] <= SMALL_MODE:
        result["last_mode_cosine"] = np.round(cosine_rows(x2), 3).tolist()
    return result


def main():
    # quadfix false positive: reports O(n^2), but the encoding loop runs over 2 encodings.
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
        for variant, c in (("raw", cube), ("unit", unit_log(cube))):
            r = report(c, size, labelled, slow)
            r["transposed"] = transposed(c, labelled, slow)
            result["encodings"][f"{name}_{variant}"] = r
    (OUT / "spectral.json").write_text(json.dumps(result, indent=1))

    print(f"base rate {result['base_rate']}, loop_nest>=2 {result['loop_nest_acc']}")
    for name, r in result["encodings"].items():
        print(
            f"{name:16} acc {r['slow_fast_acc']}  PC1 size corr {r['size_corr'][0]}"
            f"  pcs@90% {r['pcs_for_90']}  hosvd {r['hosvd_ranks']}"
            f"  type PC1 {r['transposed']['types_explained'][0]}"
            f"  2-type acc {r['transposed']['type_reduced_acc']['2']}"
        )
    print(f"wrote {OUT / 'spectral.json'}")


main()
