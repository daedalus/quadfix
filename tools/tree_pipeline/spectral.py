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

Parallel analysis (`parallel_pcs`): PCs whose variance beats every PC of the same
rank in column-permuted copies, i.e. more than unrelated columns would give.

Spec-held-out (`spec_out` block): 20 folds, no spec on both sides, since siblings
leak their label in plain LOO. Nearest centroid on the top PCs vs LDA on
LDA_PCS, LDA's wins and losses against `loop_nest >= 2`, accuracy per loop_nest,
and the control: balanced accuracy of LDA on shuffled labels (about 0.5).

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
TOP_PCS = 10  # components the classifier sees
ENERGY = 0.9  # HOSVD / PCA rank threshold
TOP_TYPES = 6  # types listed at each end of a type PC
SIMILAR_PAIRS = 8  # most similar type pairs reported
TYPE_COMPONENTS = (2, 5, 10, 20)  # type-axis reductions tried
SMALL_MODE = 8  # last modes up to this size get their full cosine matrix
PERMUTATIONS = 5  # column-permuted copies in the parallel analysis
SEED = 0
FOLDS = 20  # spec-held-out folds
LDA_PCS = 60  # nested CV picks among 10..80 score the same as 60
RIDGE = 0.1  # share of the mean within-class variance added to LDA's diagonal
MIN_USE = 0.01  # share of nodes a type needs to enter the pairs: rare types match by chance

ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
ap.add_argument("--features", default=str(DEFAULT_OUT / "features.json"))
ap.add_argument("--repo", default=str(REPO_ROOT))
ap.add_argument("--out", default=str(DEFAULT_OUT))
A = ap.parse_args()

REPO = Path(A.repo).resolve()
OUT = Path(A.out)
sys.path.insert(0, str(REPO / "src"))
import numpy as np  # noqa: E402
from cube import Cube  # noqa: E402

CUBE = Cube(A.features, REPO)
NAMES, TYPES = CUBE.names, CUBE.types


# --- encodings: one matrix per impl (cube.py) ---------------------------------
def transition(fn):
    """e.g. `for_statement -> block` adds 1 at [for_statement, block]."""
    return CUBE.transition(fn)


def depth(fn):
    """e.g. a `subscript` inside two loops adds 1 at [subscript, 2]."""
    return CUBE.depth(fn)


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


def variances(x):
    """PCA variances, largest first (column Gram matrix: the cube has fewer cells than impls)."""
    xc = x - x.mean(0)
    return np.clip(np.linalg.eigvalsh(xc.T @ xc)[::-1], 0, None)


def parallel_pcs(x):
    """PCs before the first one that a column-permuted copy matches (Horn, max over copies)."""
    rng = np.random.default_rng(SEED)
    null = np.max([variances(rng.permuted(x, axis=0)) for _ in range(PERMUTATIONS)], axis=0)
    # the appended True: when no PC falls below the null, all of them count
    return max(1, int(np.argmax(np.append(variances(x) <= null, True))))


# --- spec-held-out classifiers: predict(train z, train y, test z) -> slow? -------
def centroid(z, y, test):
    z, test = z[:, :TOP_PCS], test[:, :TOP_PCS]
    to_slow = np.linalg.norm(test - z[y].mean(0), axis=1)
    return to_slow < np.linalg.norm(test - z[~y].mean(0), axis=1)


def lda(z, y, test):
    """Centroids compared in within-class units: a quiet PC that splits the classes counts."""
    slow, fast = z[y], z[~y]
    mid = (slow.mean(0) + fast.mean(0)) / 2
    within = sum((c - c.mean(0)).T @ (c - c.mean(0)) / len(c) for c in (slow, fast)) / 2
    ridge = RIDGE * np.trace(within) / len(within) * np.eye(len(within))
    # pinv: a class of identical impls leaves `within` singular
    return (test - mid) @ (np.linalg.pinv(within + ridge) @ (slow.mean(0) - fast.mean(0))) > 0


def spec_folds(x, specs):
    """(test mask, train scores, test scores) per fold; the PCs see the training specs only."""
    # quadfix false positive: reports O(n^2), but the loop runs over the 20 FOLDS.
    fold = np.unique(specs, return_inverse=True)[1] % FOLDS
    for k in np.unique(fold):
        test = fold == k
        if test.all():
            raise ValueError("spec-held-out folds need at least two specs")
        mean = x[~test].mean(0)
        train = x[~test] - mean
        axes = np.linalg.eigh(train.T @ train)[1][:, ::-1][:, :LDA_PCS]
        yield test, train @ axes, (x[test] - mean) @ axes


def held_out(folds, y, predict):
    """Predictions with each impl's spec held out; a one-class training set predicts that class."""
    guess = np.zeros(len(y), dtype=bool)
    for test, z, z_test in folds:
        known = y[~test]
        mixed = known.any() and not known.all()
        guess[test] = predict(z, known, z_test) if mixed else known[0]
    return guess


def balanced(guess, y):
    """Mean of the per-class accuracies: chance is 0.5 at any base rate."""
    return float(np.mean([(guess[y == c] == c).mean() for c in np.unique(y)]))


def spec_out(x, specs, slow, nest):
    # quadfix false positive: reports O(n^2), but the loop_nest comprehension runs over its few values.
    folds = list(spec_folds(x, specs))
    ok = held_out(folds, slow, lda) == slow
    base = (nest >= 2) == slow
    shuffled = np.random.default_rng(SEED).permutation(slow)
    return {
        "centroid": round(float((held_out(folds, slow, centroid) == slow).mean()), 3),
        "lda": round(float(ok.mean()), 3),
        "wins": int((ok & ~base).sum()),
        "losses": int((~ok & base).sum()),
        "lda_shuffled": round(balanced(held_out(folds, shuffled, lda), shuffled), 3),
        "by_loop_nest": {
            str(d): {
                "n": int((nest == d).sum()),
                "lda": round(float(ok[nest == d].mean()), 3),
                "loop_nest": round(float(base[nest == d].mean()), 3),
            }
            for d in np.unique(nest)
        },
    }


def report(cube, size, labelled, slow):
    # quadfix false positive: reports O(n^2), but the size_corr loop runs over 3 components.
    x = cube.reshape(len(cube), -1)
    x = x[:, x.any(0)]  # all-zero cells carry nothing
    z, ev = pca(x)
    specs, nest = CUBE.column("spec")[labelled], CUBE.column("loop_nest")[labelled]
    layer_rank = np.array([effective_rank(layer) for layer in cube])
    return {
        "shape": list(cube.shape),
        "explained": [round(float(v), 4) for v in ev[:5]],
        "pcs_for_90": rank_for(ev),
        "parallel_pcs": parallel_pcs(x),
        "size_corr": [round(abs(float(np.corrcoef(z[:, k], size)[0, 1])), 3) for k in range(3)],
        "layer_rank_median": float(np.median(layer_rank)),
        "hosvd_ranks": hosvd_ranks(cube),
        "slow_fast_acc": round(loo_centroid(z[labelled, :TOP_PCS], slow), 3),
        "spec_out": spec_out(x[labelled], specs, slow, nest),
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
    size = CUBE.column("n_nodes").astype(float)
    labelled, slow = CUBE.labels()
    nest = (CUBE.column("loop_nest") >= 2)[labelled]

    result = {
        "n_impls": len(NAMES),
        "n_types": len(TYPES),
        "n_labelled": int(labelled.sum()),
        "base_rate": round(float(max(slow.mean(), 1 - slow.mean())), 3),
        "loop_nest_acc": round(float((nest == slow).mean()), 3),
        "encodings": {},
    }
    for name, encode in (("transition", transition), ("depth", depth)):
        cube = CUBE.stack(encode)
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
            f"  parallel pcs {r['parallel_pcs']}  spec-out lda {r['spec_out']['lda']}"
            f" (+{r['spec_out']['wins']}/-{r['spec_out']['losses']} vs loop_nest)"
        )
    print(f"wrote {OUT / 'spectral.json'}")


main()
