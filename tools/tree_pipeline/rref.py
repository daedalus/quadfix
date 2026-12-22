#!/usr/bin/env python3
"""RREF stage of the quadfix tree-analysis pipeline (numpy).

Exact Gaussian elimination (mod PRIME, every relation re-checked over the
rationals) on the impl cube (cube.py), per encoding:

  modes        exact rank of each unfolding vs the PCA rank for 90% energy
  duplicates   impls whose matrix equals an earlier impl's
  features     the null space of impls x features: each dependent feature as an
               exact combination of pivot features; a relation whose left side
               is non-zero in more than RARE impls is a law (e.g.
               parameters@0 = function_definition@0), else a coincidence
  type_totals  the same on node-type totals (summed over the last axis)
  layer_rank   exact rank of each impl's matrix; for depth it is the count of
               loop-depth levels used, scored as `rank >= t` -> slow against
               the base rate and `loop_nest >= 2`

and the grammar laws (`laws`): identities the Python grammar and the encoders
force on every impl, e.g. one `parameters` per `function_definition`, one named
parent per node but the root. selfcheck.py fails on any violation; a broken law
means a broken extractor, not an unusual impl.

Reads <out>/features.json (extract_features.py); writes <out>/rref.json.
numpy comes with the `test` extra.

Usage:
    python3 rref.py [--features DIR/features.json] [--repo REPO] [--out DIR]
"""

import argparse
import json
import sys
import tempfile
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"
PRIME = 2**31 - 1  # products of two residues fit in int64
ENERGY = 0.9  # PCA rank threshold
RARE = 3  # a relation seen in at most this many impls may hold by chance
RANK_THRESHOLDS = (2, 3, 4)  # `layer rank >= t` -> slow
SHOW = 5  # relations printed per encoding
ROOT = "function_definition"  # each impl's tree root: the one named node without a parent


# --- exact elimination --------------------------------------------------------
def rref_mod(m):
    """Reduced row echelon form mod PRIME: (R, pivot columns)."""
    # quadfix false positive: reports O(n^2), but each pivot is one vectorized row reduction.
    m = np.array(m, dtype=np.int64) % PRIME
    pivots, r = [], 0
    for c in range(m.shape[1]):
        if r == m.shape[0]:
            break
        nz = np.flatnonzero(m[r:, c])
        if not len(nz):
            continue
        k = r + nz[0]
        m[[r, k]] = m[[k, r]]
        m[r] = m[r] * pow(int(m[r, c]), PRIME - 2, PRIME) % PRIME
        col = m[:, c].copy()
        col[r] = 0
        m = (m - col[:, None] * m[r][None, :] % PRIME) % PRIME
        pivots.append(c)
        r += 1
    return m, pivots


def exact_rank(m):
    return len(rref_mod(m)[1])


def rational(a):
    """The fraction p/q, |p|, |q| <= sqrt(PRIME/2), congruent to a; None if there is none."""
    bound = isqrt(PRIME // 2)
    r0, r1, s0, s1 = PRIME, int(a), 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1, s0, s1 = r1, r0 - q * r1, s1, s0 - q * s1
    return Fraction(r1, s1) if 0 < abs(s1) <= bound else None


def holds(a, f, coef):
    """a[:, f] == sum(v * a[:, p]) exactly, in integers scaled by the denominators."""
    scale = lcm(*(v.denominator for v in coef.values())) if coef else 1
    weights = np.array(
        [v.numerator * (scale // v.denominator) for v in coef.values()], dtype=object
    )
    rhs = a[:, list(coef)].astype(object) @ weights if coef else 0
    return bool((a[:, f].astype(object) * scale == rhs).all())


def relations(a, names):
    """Each dependent non-zero column of a as an exact combination of the pivot columns."""
    # quadfix false positive: reports O(n^2), but each free column reads one RREF column.
    used = np.flatnonzero(a.any(0))
    a = a[:, used]
    r, pivots = rref_mod(a)
    support = (a != 0).sum(0)
    found, unverified = [], 0
    for f in sorted(set(range(a.shape[1])) - set(pivots)):
        coef = {pivots[i]: rational(r[i, f]) for i in range(len(pivots)) if r[i, f]}
        if None in coef.values() or not holds(a, f, coef):
            unverified += 1
            continue
        rhs = {names[used[p]]: str(v) for p, v in coef.items()}
        found.append({"lhs": names[used[f]], "rhs": rhs, "support": int(support[f])})
    laws = sum(rel["support"] > RARE for rel in found)
    return {
        "nonzero": len(used),
        "independent": len(pivots),
        "laws": laws,
        "coincidences": len(found) - laws,
        "unverified": unverified,
        "relations": sorted(found, key=lambda rel: -rel["support"]),
    }


# --- per-encoding report ------------------------------------------------------
def energy_rank(m):
    s2 = np.linalg.svd(m.astype(float), compute_uv=False) ** 2
    return int(np.searchsorted(np.cumsum(s2 / s2.sum()), ENERGY)) + 1


def mode_ranks(cube):
    """Exact vs 90%-energy rank of each unfolding (zero columns dropped)."""
    # quadfix false positive: reports O(n^2), but the loop runs over the cube's 3 modes.
    out = []
    for mode in range(3):
        mu = np.moveaxis(cube, mode, 0).reshape(cube.shape[mode], -1)
        mu = mu[:, mu.any(0)]
        out.append(
            {"shape": list(mu.shape), "exact_rank": exact_rank(mu), "energy_rank": energy_rank(mu)}
        )
    return out


def duplicate_groups(flat):
    """Names of impls sharing one matrix, e.g. [["a_fast", "b_fast"]]."""
    groups = {}
    for name, row in zip(CUBE.names, flat, strict=True):
        groups.setdefault(row.tobytes(), []).append(name)
    return [g for g in groups.values() if len(g) > 1]


def corr(x, y):
    """Pearson correlation; None when either side is constant (e.g. one impl)."""
    if np.std(x) == 0 or np.std(y) == 0:
        return None
    return round(float(np.corrcoef(x, y)[0, 1]), 3)


def accuracy(predicted, slow):
    """Share of labelled impls predicted right; None with no labelled impl."""
    return round(float((predicted == slow).mean()), 3) if len(slow) else None


def layer_ranks(cube, labelled, slow):
    """Exact rank of each impl's matrix (zero rows and columns dropped) and `rank >= t` -> slow."""
    from cube import MAX_DEPTH

    rank = np.array([exact_rank(m[m.any(1)][:, m.any(0)]) for m in cube])
    nest = CUBE.column("loop_nest")
    return rank, {
        "min": int(rank.min()),
        "median": float(np.median(rank)),
        "max": int(rank.max()),
        "corr_loop_nest": corr(rank, np.minimum(nest, MAX_DEPTH) + 1),
        "acc": {str(t): accuracy(rank[labelled] >= t, slow) for t in RANK_THRESHOLDS},
    }


def encoding(cube, columns, labelled, slow):
    flat = cube.reshape(len(cube), -1)
    groups = duplicate_groups(flat)
    rank, layer = layer_ranks(cube, labelled, slow)
    duplicates = sum(len(g) - 1 for g in groups)
    return {
        "shape": list(cube.shape),
        "modes": mode_ranks(cube),
        "distinct": len(cube) - duplicates,
        "duplicates": duplicates,
        "duplicate_groups": groups,
        "features": relations(flat, columns),
        "type_totals": relations(cube.sum(2), TYPES),
        "layer_rank": layer,
        "layer_rank_is_levels": round(float((rank == (cube.sum(1) > 0).sum(1)).mean()), 3),
    }


# --- grammar laws: exact identities every impl must satisfy -------------------
def law_table(t, d):
    """Law name -> (holds per impl, what it counts per impl) on the transition and depth cubes."""
    idx = CUBE.type_index
    total = d.sum(2)
    zero = np.zeros(len(d), dtype=np.int64)

    def n(x):
        return total[:, idx[x]] if x in idx else zero

    def edge(p, c):
        return t[:, idx[p], idx[c]] if p in idx and c in idx else zero

    root = np.zeros(len(TYPES), dtype=np.int64)
    root[idx[ROOT]] = 1
    used = d.sum(1) > 0
    levels = used.sum(1)
    return {
        "one parameters per function_definition": (n("parameters") == n(ROOT), n(ROOT)),
        "one name per function_definition": (edge(ROOT, "identifier") == n(ROOT), n(ROOT)),
        "one body per function_definition": (edge(ROOT, "block") == n(ROOT), n(ROOT)),
        "one string_start per string": (n("string_start") == n("string"), n("string")),
        "one string_end per string": (n("string_end") == n("string"), n("string")),
        "one argument list per call": (
            edge("call", "argument_list") + edge("call", "generator_expression") == n("call"),
            n("call"),
        ),
        # transition counts each node under its parent, depth counts each node once
        "one named parent per node but the root": ((t.sum(1) == total - root).all(1), total.sum(1)),
        "root at loop depth 0": (d[:, idx[ROOT], 0] >= 1, n(ROOT)),
        # a loop at depth k nests its body at k + 1: no depth level is skipped
        "loop depths used are 0..k": (
            (used == (np.arange(used.shape[1]) < levels[:, None])).all(1),
            levels - 1,
        ),
    }


def grammar_laws(t, d):
    """Per law: impls checked, impls where it counts something, and the violators."""
    # quadfix false positive: reports O(n^2), but the loop runs over the fixed law table.
    out = {}
    for name, (holds_, counted) in law_table(t, d).items():
        out[name] = {
            "checked": len(holds_),
            "support": int((counted > 0).sum()),
            "violations": [CUBE.names[i] for i in np.flatnonzero(~holds_)],
        }
    return out


def print_summary(result):
    # quadfix false positive: reports O(n^2), but it prints SHOW relations per encoding.
    print(f"base rate {result['base_rate']}, loop_nest>=2 {result['loop_nest_acc']}")
    for name, r in result["encodings"].items():
        f = r["features"]
        print(
            f"{name:11} ranks {[m['exact_rank'] for m in r['modes']]}"
            f" (90% energy {[m['energy_rank'] for m in r['modes']]})  distinct {r['distinct']}"
            f"  relations {f['laws']} laws + {f['coincidences']} coincidences"
            f"  layer rank acc {r['layer_rank']['acc']}"
        )
        for rel in f["relations"][:SHOW]:
            rhs = " + ".join(f"{v}*{k}" for k, v in rel["rhs"].items()) or "0"
            print(f"    [{rel['support']}] {rel['lhs']} = {rhs}")
    broken = [name for name, law in result["laws"].items() if law["violations"]]
    print(f"grammar laws: {len(result['laws'])} checked, broken: {broken or 'none'}")


def main() -> None:
    global CUBE, TYPES  # read by the helpers above; loading them needs --repo and --features
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--features", default=str(DEFAULT_OUT / "features.json"))
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    A = ap.parse_args()

    REPO = Path(A.repo).resolve()
    OUT = Path(A.out)
    sys.path.insert(0, str(REPO / "src"))
    from cube import MAX_DEPTH, Cube

    CUBE = Cube(A.features, REPO)
    TYPES = CUBE.types
    # quadfix false positive: reports O(n^2), but columns holds one name per transition cell.
    labelled, slow = CUBE.labels()
    nest = (CUBE.column("loop_nest") >= 2)[labelled]
    columns = {
        "transition": [f"{p}->{c}" for p in TYPES for c in TYPES],
        "depth": [f"{t}@{d}" for t in TYPES for d in range(MAX_DEPTH + 1)],
    }
    result = {
        "n_impls": len(CUBE.names),
        "n_types": len(TYPES),
        "n_labelled": int(labelled.sum()),
        "base_rate": round(float(max(slow.mean(), 1 - slow.mean())), 3) if len(slow) else None,
        "loop_nest_acc": accuracy(nest, slow),
        "encodings": {},
    }
    cubes = {
        name: CUBE.stack(encode).astype(np.int64)
        for name, encode in (("transition", CUBE.transition), ("depth", CUBE.depth))
    }
    for name, cube in cubes.items():
        result["encodings"][name] = encoding(cube, columns[name], labelled, slow)
    result["laws"] = grammar_laws(cubes["transition"], cubes["depth"])
    (OUT / "rref.json").write_text(json.dumps(result, indent=1))

    print_summary(result)
    print(f"wrote {OUT / 'rref.json'}")


if __name__ == "__main__":
    main()
