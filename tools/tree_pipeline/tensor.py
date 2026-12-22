#!/usr/bin/env python3
"""Tensor stage of the quadfix tree-analysis pipeline (numpy).

Nonnegative CP (PARAFAC) and Tucker of the impl cube (cube.py), per encoding,
log1p + unit norm (size removed):

  ranks        per CP rank: fit, core consistency (corcondia) and slow-vs-fast
               LOO nearest-centroid accuracy on the impl loadings
  chosen_rank  the largest rank with corcondia >= CONSISTENT: past it the
               trilinear model overfits
  stability    congruence of the chosen fit with refits from other seeds (1 = same)
  tucker_fit   Tucker (HOOI) at the chosen rank on every mode, for comparison
  components   per component: top node types on each axis, weight, correlation
               with slow and with n_nodes, top-loading impls
  impls        per impl: loadings, dominant component, residual of its matrix

Reads <out>/features.json (extract_features.py) for labels; writes
<out>/tensor.json. numpy comes with the `test` extra.

Usage:
    python3 tensor.py [--features DIR/features.json] [--repo REPO] [--out DIR] [--iters N]
"""

import argparse
import json
import sys
import tempfile
from pathlib import Path

import numpy as np
from cp import congruence, corcondia, ncp_hals, reconstruct, tucker_fit

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"
RANKS = (1, 2, 3, 4, 5, 6, 8)  # CP ranks swept
CONSISTENT = 50  # corcondia below this: overfactored (Bro & Kiers)
SEED = 0
STABILITY_SEEDS = (1, 2)  # refits compared with the SEED fit
ITERS = 200  # HALS sweeps per fit
TOP = 5  # entries listed per component axis


def corr(a, b):
    """Pearson correlation; 0 when either side is constant (no NaN in the JSON)."""
    if np.std(a) == 0 or np.std(b) == 0:
        return 0.0
    return round(float(np.corrcoef(a, b)[0, 1]), 3)


def top(v, names):
    """e.g. [["call", 0.99], ["parameters", 0.1]]: the TOP largest entries of v."""
    return [[names[i], round(float(v[i]), 3)] for i in np.argsort(-v)[:TOP]]


# --- the rank sweep -----------------------------------------------------------
def sweep(x, labelled, slow, iters=ITERS):
    """Fit every rank in RANKS once: ({rank: scores}, {rank: factors})."""
    from cube import loo_centroid

    scores, fits = {}, {}
    for rank in RANKS:
        f, fit = ncp_hals(x, rank, SEED, iters)
        fits[rank] = f
        scores[str(rank)] = {
            "fit": round(fit, 4),
            "corcondia": round(corcondia(x, f), 1),
            "acc": round(float(loo_centroid(f[0][labelled], slow)), 3),
        }
    return scores, fits


def by_weight(f):
    """Components reordered heaviest first, so index 0 is the largest."""
    order = np.argsort(-np.linalg.norm(f[0], axis=0))
    return [a[:, order] for a in f]


def components(f, axis, labelled, slow, size):
    # quadfix false positive: reports O(n^2), but the loop runs over the rank (<= 8) components.
    out = []
    for r in range(f[0].shape[1]):
        a = f[0][:, r]
        out.append(
            {
                "weight": round(float(np.linalg.norm(a)), 3),
                "types": top(f[1][:, r], TYPES),
                "axis2": top(f[2][:, r], axis),
                "corr_slow": corr(a[labelled], slow),
                "corr_size": corr(a, size),
                "top_impls": [NAMES[i] for i in np.argsort(-a)[:TOP]],
            }
        )
    return out


def encoding(x, axis, labelled, slow, size, iters=ITERS):
    """Sweep, choose the rank, then describe the chosen fit."""
    scores, fits = sweep(x, labelled, slow, iters)
    rank = max(r for r in RANKS if scores[str(r)]["corcondia"] >= CONSISTENT or r == RANKS[0])
    f = by_weight(fits[rank])

    # stability: refits from other seeds should find the same components
    refits = [ncp_hals(x, rank, s, iters)[0] for s in STABILITY_SEEDS]
    residual = np.linalg.norm((x - reconstruct(f)).reshape(len(x), -1), axis=1)
    return {
        "shape": list(x.shape),
        "ranks": scores,
        "chosen_rank": rank,
        "chosen_fit": scores[str(rank)]["fit"],
        "stability": round(float(np.mean([congruence(f, g) for g in refits])), 3),
        "tucker_fit": round(tucker_fit(x, [min(rank, s) for s in x.shape]), 4),
        "components": components(f, axis, labelled, slow, size),
        "loadings": f[0],
        "residual": residual,
    }


def per_impl(result):
    """Move each encoding's loadings and residuals into one record per impl."""
    # quadfix false positive: reports O(n^3), but it is 2 encodings x impls x rank (<= 8) loadings.
    impls = {n: {} for n in NAMES}
    for name, enc in result["encodings"].items():
        loadings, residual = enc.pop("loadings"), enc.pop("residual")
        for i, n in enumerate(NAMES):
            impls[n][name] = {
                "dominant": int(np.argmax(loadings[i])),
                "residual": round(float(residual[i]), 4),
                "loadings": [round(float(v), 3) for v in loadings[i]],
            }
    return impls


def print_summary(result):
    print(f"base rate {result['base_rate']}, loop_nest>=2 {result['loop_nest_acc']}")
    for name, r in result["encodings"].items():
        best = max(s["acc"] for s in r["ranks"].values())
        print(
            f"{name:11} rank {r['chosen_rank']}  CP fit {r['chosen_fit']}"
            f"  Tucker fit {r['tucker_fit']}  stability {r['stability']}"
            f"  acc {r['ranks'][str(r['chosen_rank'])]['acc']} (best rank {best})"
        )


def main() -> None:
    global NAMES, TYPES  # read by the helpers above; loading them needs --repo and --features
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--features", default=str(DEFAULT_OUT / "features.json"))
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    ap.add_argument("--iters", type=int, default=ITERS)
    A = ap.parse_args()

    REPO = Path(A.repo).resolve()
    OUT = Path(A.out)
    sys.path.insert(0, str(REPO / "src"))
    from cube import MAX_DEPTH, Cube, unit_log

    CUBE = Cube(A.features, REPO)
    NAMES, TYPES = CUBE.names, CUBE.types
    AXES = {"transition": TYPES, "depth": [f"depth{d}" for d in range(MAX_DEPTH + 1)]}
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
    for name, encode in (("transition", CUBE.transition), ("depth", CUBE.depth)):
        x = unit_log(CUBE.stack(encode))
        result["encodings"][name] = encoding(x, AXES[name], labelled, slow, size, A.iters)
    result["impls"] = per_impl(result)
    (OUT / "tensor.json").write_text(json.dumps(result, indent=1))

    print_summary(result)
    print(f"wrote {OUT / 'tensor.json'}")


if __name__ == "__main__":
    main()
