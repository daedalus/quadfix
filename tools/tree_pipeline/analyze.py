#!/usr/bin/env python3
"""Stage 3 of the quadfix tree-analysis pipeline.

Consumes <out>/features.json (from extract_features.py) plus the repo's
library.toml (impl sources, for token diffs) and produces <out>/analysis.json:

  classes        complexity-class census split by decoy/non-decoy
  strata         spec partition: optimizable / boundary / value-parameter / subquadratic
  nest_class     nesting-depth x class cross-tabulation
  pairs          slow->fast playbook: per-spec feature averages, shape->technique matrix
  family         builtin-offload specs (static bound identical for slow & fast form)
  nearmiss       decoy token-diff analysis (names masked): edit sizes, mutation
                 categories, minimal mutants, closest-sibling classes
  clones         impls sharing an identical normalized tree
  mechanisms     the SPEC_MECHANISM join: pattern tags x rewrite mechanism, table drift
  predictability LOO-CV decision-tree experiments (A: complexity, B/B2: decoys,
                 C: family slow-vs-fast)
  hidden         hidden-cost quadratics vs amortized fast impls

Usage:
    python3 analyze.py [--features DIR/features.json] [--repo REPO] [--out DIR]
"""

import argparse
import difflib
import json
import math
import re
import sys
import tempfile
import tokenize
import tomllib
from collections import Counter, defaultdict
from io import StringIO
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"


SLOW_CLS = {"quadratic", "cubic+", "exponential"}
FAST_CLS = {"linear", "constant"}
FAST_STRA = FAST_CLS | {"n-param", "linearithmic"}  # subquadratic fast roles


# ---- strata partition (generic, no hardcoded spec names) -----------------------
def pure_param(bound):
    """Bound made only of non-n identifier factors: loop over a scalar value."""
    b = bound.replace(" ", "")
    inner = b[2:-1] if b.startswith("O(") and b.endswith(")") else b
    if inner in ("", "1"):
        return False
    factors = inner.split("*")
    return all(
        f != "n" and not f.startswith("n^") and f != "nlogn" and not f.isdigit() and f != "logn"
        for f in factors
    ) and any(f.isidentifier() for f in factors)


def technique(r):
    if r["n_loops"] == 0:
        return "closed-form"
    if r["aux"]["uses_heap"]:
        return "heap"
    if r["n_amortized_while"] > 0:
        return "monotonic stack/deque"
    if r["aux"]["uses_deque"]:
        return "deque window"
    if r["aux"]["uses_set"] or r["aux"]["uses_dict"]:
        return "hashing (set/dict)"
    return "single-pass restructure"


def slow_shape(r):
    if r["loop_nest"] >= 3:
        return "triple nest"
    if r["loop_nest"] == 2:
        return "double nest"
    return "hidden cost in loop"


FEATS_AVG = [
    "loop_nest",
    "n_for",
    "n_while",
    "n_amortized_while",
    "n_pop",
    "n_push",
    "n_calls",
    "n_comprehensions",
    "n_nodes",
]


def agg(rs, k):
    return sum(r[k] for r in rs) / len(rs)


# ---- decoy near-miss with function-name masking -------------------------------
CAT = {
    "comparison operator": re.compile(r"^(<=|>=|==|!=|<|>)$"),
    "integer literal": re.compile(r"^-?\d+$"),
    "arithmetic operator": re.compile(r"^(\+|\*|//|%|&|\||\^|<<|>>|-)$"),
    "container method": re.compile(
        r"^(popleft|pop|append|appendleft|heappop|heappush|add|discard|remove)$"
    ),
    "builtin call": re.compile(
        r"^(range|len|enumerate|sum|min|max|sorted|set|dict|deque|abs|gcd)$"
    ),
}


def toks_masked(src):
    out, seen_def = [], False
    for t in tokenize.generate_tokens(StringIO(src).readline):
        if t.type in (
            tokenize.COMMENT,
            tokenize.NL,
            tokenize.NEWLINE,
            tokenize.INDENT,
            tokenize.DEDENT,
            tokenize.ENCODING,
            tokenize.ENDMARKER,
        ):
            continue
        s = t.string
        if not seen_def and s == "def":
            seen_def = True
            out.append(s)
            continue
        if seen_def and len(out) == 1:  # function name right after def
            out.append("F")
            continue
        out.append(s)
    return out


def categorize(x):
    for name, rx in CAT.items():
        if rx.match(x):
            return name
    return "identifier/other"


# ---- predictability: leave-one-out CV decision trees ---------------------------
FEATURES = [
    "loop_nest",
    "n_while",
    "n_amortized_while",
    "n_comprehensions",
    "n_for",
    "n_pop",
    "n_push",
    "n_calls",
    "n_if",
    "n_nodes",
]


def entropy(labels):
    c = Counter(labels)
    tot = len(labels)
    return -sum(v / tot * math.log2(v / tot) for v in c.values())


def _counts_entropy(counts, first):
    # entropy() from running counts: terms summed in the order each label first
    # appears in the row list, as Counter sees them, so the float is bit-identical
    tot = sum(counts.values())
    order = sorted(counts, key=first.__getitem__)
    return -sum(counts[k] / tot * math.log2(counts[k] / tot) for k in order)


def _side_entropies(groups, labels):
    """Entropy of the rows in groups[0..g], for every g. groups: row positions
    sharing one value; labels[p]: label of position p."""
    # quadfix false positive: reports O(n^2) for _counts_entropy after each group, but it walks the
    # distinct labels, a fixed few: linear in the rows.
    counts, first, out = Counter(), {}, []
    for group in groups:
        for p in group:
            lab = labels[p]
            counts[lab] += 1
            first[lab] = min(first.get(lab, p), p)
        out.append(_counts_entropy(counts, first))
    return out


def best_split(X, y, idxs):
    """(gain, feature, threshold) of the best `x[feature] <= threshold` split.
    One sort and two sweeps per feature: O(F n log n), not a rescan per threshold."""
    # quadfix false positive: reports O(n^2) for features x rows, but the feature list is fixed: one
    # sort and two sweeps per feature, O(n log n).
    n = len(idxs)
    labels = [y[i] for i in idxs]
    base = entropy(labels)
    best = None
    for fi in range(len(X[0])):
        # positions grouped by value, ascending; group g is the threshold vals[g]
        vals, groups = [], []
        for p in sorted(range(n), key=lambda p: X[idxs[p]][fi]):
            v = X[idxs[p]][fi]
            if not vals or v != vals[-1]:
                vals.append(v)
                groups.append([])
            groups[-1].append(p)

        # left of threshold g: groups 0..g; right: groups g+1..; the last leaves none
        left_e = _side_entropies(groups, labels)
        right_e = _side_entropies(groups[:0:-1], labels)[::-1]
        size = 0
        for g in range(len(groups) - 1):
            size += len(groups[g])
            e = size / n * left_e[g] + (n - size) / n * right_e[g]
            gain = base - e
            if best is None or gain > best[0]:
                best = (gain, fi, vals[g])
    return best


def build(X, y, idxs, depth):
    labels = [y[i] for i in idxs]
    if not labels or entropy(labels) == 0 or depth == 0:
        return ("leaf", Counter(labels).most_common(1)[0][0] if labels else 0)
    b = best_split(X, y, idxs)
    if b is None or b[0] <= 1e-9:
        return ("leaf", Counter(labels).most_common(1)[0][0])
    _, fi, v = b
    left = [i for i in idxs if X[i][fi] <= v]
    right = [i for i in idxs if X[i][fi] > v]
    return ("split", fi, v, build(X, y, left, depth - 1), build(X, y, right, depth - 1))


def predict(t, x):
    while t[0] == "split":
        _, fi, v, left, right = t
        t = left if x[fi] <= v else right
    return t[1]


def loo(X, y, depth=3):
    # quadfix false positive: reports O(n^2), and leave-one-out retrains once per row by definition:
    # n trees of O(n log n) each; 871 rows take ~7 s.
    if len(set(y)) < 2:
        return None
    ok = 0
    for i in range(len(y)):
        idxs = [j for j in range(len(y)) if j != i]
        t = build(X, y, idxs, depth)
        ok += predict(t, X[i]) == y[i]
    return ok / len(y)


def base_of(y):
    return Counter(y).most_common(1)[0][1] / len(y)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--features", default=str(DEFAULT_OUT / "features.json"))
    ap.add_argument("--repo", default=str(REPO_ROOT))
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    A = ap.parse_args()

    FEAT = json.loads(Path(A.features).read_text())
    ROWS = FEAT["rows"]

    sys.path.insert(0, str(Path(A.repo).resolve() / "src"))

    LIB = Path(A.repo).resolve() / "src" / "quadfix" / "library.toml"
    with open(LIB, "rb") as fh:
        SRC = {e["name"]: e["src"] for e in tomllib.load(fh)["impl"]}

    by_spec = defaultdict(list)
    for r in ROWS:
        by_spec[r["spec"]].append(r)
    N_SPECS = len(by_spec)
    N_DECOY = sum(1 for r in ROWS if r["decoy"])
    N_ND = len(ROWS) - N_DECOY

    # quadfix false positive: reports O(n^4), but its nested loops walk one spec's impls,
    # one pair or one pair's token diff; the cost is the leave-one-out trees (loo), ~7 s on 871 rows.
    # ---- class census -------------------------------------------------------------
    classes = defaultdict(lambda: Counter())
    for r in ROWS:
        classes[r["cls"]][r["decoy"]] += 1
    classes = {k: {"nondecoy": v[False], "decoy": v[True]} for k, v in sorted(classes.items())}
    print("== class census (non-decoy / decoy) ==")
    for k, v in classes.items():
        print(f"  {k:14s} {v['nondecoy']:4d} / {v['decoy']:4d}")

    # ---- nesting x class (non-decoys) ---------------------------------------------
    nest_class = defaultdict(lambda: Counter())
    for r in ROWS:
        if not r["decoy"]:
            nest_class[r["loop_nest"]][r["cls"]] += 1
    nest_class = {int(n): dict(c) for n, c in sorted(nest_class.items())}
    fast_nested = sum(
        c.get(k, 0) for n, c in nest_class.items() if n >= 2 for k in FAST_STRA | {"parametric"}
    )
    hidden_q = sum(c.get(k, 0) for n, c in nest_class.items() if n <= 1 for k in SLOW_CLS)
    n_quadratic_nd = classes.get("quadratic", {}).get("nondecoy", 0)

    family_pairs = []  # (spec, slow, fast): exactly 2 non-decoys, same class, fast >=1.5x nodes
    value_param_specs = set()
    for spec, rs in by_spec.items():
        nd = [r for r in rs if not r["decoy"]]
        if any(pure_param(r["air_bound"]) for r in nd):
            value_param_specs.add(spec)
        if (
            len(nd) == 2
            and nd[0]["cls"] == nd[1]["cls"]
            and nd[1]["n_nodes"] >= 1.5 * nd[0]["n_nodes"]
        ):
            family_pairs.append((spec, nd[0], nd[1]))
    family_pair_specs = {s for s, _, _ in family_pairs}

    strata_specs = {"optimizable": [], "boundary": [], "family": [], "subquadratic": []}
    for spec, rs in by_spec.items():
        nd = [r for r in rs if not r["decoy"]]
        has_slow = any(r["cls"] in SLOW_CLS for r in nd)
        has_fast = any(r["cls"] in FAST_STRA for r in nd)
        in_family = (spec in value_param_specs or spec in family_pair_specs) and not has_fast
        if has_slow and has_fast:
            strata_specs["optimizable"].append(spec)
        elif in_family:
            strata_specs["family"].append(spec)
        elif has_slow:
            strata_specs["boundary"].append(spec)
        else:
            strata_specs["subquadratic"].append(spec)
    for k in strata_specs:
        strata_specs[k].sort()
    assert sum(len(v) for v in strata_specs.values()) == N_SPECS, "strata must partition specs"
    print("\n== strata ==")
    for k, v in strata_specs.items():
        print(f"  {k:14s} {len(v):3d}  {v[:12]}{' ...' if len(v) > 12 else ''}")

    # ---- slow -> fast playbook -----------------------------------------------------
    pairs_all = []  # slow(n2+) + fast(any faster class) — per hand-doc definition
    pairs_strict = []  # fast side strictly O(n)/O(1)
    for spec, rs in by_spec.items():
        slow = [r for r in rs if not r["decoy"] and r["cls"] in SLOW_CLS]
        fast = [r for r in rs if not r["decoy"] and r["cls"] not in SLOW_CLS]
        if slow and fast:
            pairs_all.append((spec, slow, fast))
            if any(r["cls"] in FAST_CLS for r in fast):
                pairs_strict.append((spec, slow, fast))

    matrix = Counter()
    tech_examples = defaultdict(list)
    shape_examples = defaultdict(list)
    for spec, slow, fast in pairs_strict:
        for s in slow:
            shape_examples[slow_shape(s)].append((spec, s["name"]))
        for f in fast:
            tech_examples[technique(f)].append((spec, f["name"]))
        s0 = slow_shape(max(slow, key=lambda r: (r["cls"] == "cubic+", r["loop_nest"])))
        f0 = technique(min(fast, key=lambda r: r["n_loops"] != 0))
        matrix[(s0, f0)] += 1

    averages = {}
    for k in FEATS_AVG:
        averages[k] = {
            "slow": sum(agg(s, k) for _, s, _ in pairs_all) / len(pairs_all),
            "fast": sum(agg(f, k) for _, _, f in pairs_all) / len(pairs_all),
        }
    for k in ["uses_stackish", "uses_deque", "uses_set"]:
        averages[k] = {
            "slow": sum(1 if any(r["aux"][k] for r in s) else 0 for _, s, _ in pairs_all)
            / len(pairs_all),
            "fast": sum(1 if any(r["aux"][k] for r in f) else 0 for _, _, f in pairs_all)
            / len(pairs_all),
        }

    print(f"\n== pairs: {len(pairs_all)} specs (strict fast side: {len(pairs_strict)}) ==")
    for k, v in averages.items():
        print(f"  {k:20s} slow {v['slow']:6.2f}  fast {v['fast']:6.2f}")

    # ---- same-class family: improvements invisible to the static bound ------------
    # one flag per pair, so the split needs no `t in param_pairs` scan
    is_param = [
        pure_param(s["air_bound"]) or pure_param(f["air_bound"]) for _, s, f in family_pairs
    ]
    param_pairs = [t for t, flag in zip(family_pairs, is_param, strict=True) if flag]
    nworld_pairs = [t for t, flag in zip(family_pairs, is_param, strict=True) if not flag]
    same_cls = sum(1 for _, s, f in family_pairs if s["cls"] == f["cls"])
    fam_stats = {
        "n_specs": len(family_pairs),
        "n_value_param": len(value_param_specs),
        "n_param_pairs": len(param_pairs),
        "n_nworld_pairs": len(nworld_pairs),
        "param_specs": sorted(s for s, _, _ in param_pairs),
        "nworld_specs": sorted(s for s, _, _ in nworld_pairs),
        "same_class": same_cls,
        "nodes_slow": sum(s["n_nodes"] for _, s, _ in family_pairs) / max(1, len(family_pairs)),
        "nodes_fast": sum(f["n_nodes"] for _, _, f in family_pairs) / max(1, len(family_pairs)),
        "calls_slow": sum(s["n_calls"] for _, s, _ in family_pairs) / max(1, len(family_pairs)),
        "calls_fast": sum(f["n_calls"] for _, _, f in family_pairs) / max(1, len(family_pairs)),
        "loops_slow": sum(s["n_loops"] for _, s, _ in family_pairs) / max(1, len(family_pairs)),
        "loops_fast": sum(f["n_loops"] for _, _, f in family_pairs) / max(1, len(family_pairs)),
        "pairs": [
            {
                "spec": s,
                "slow": a["name"],
                "fast": b["name"],
                "cls": a["cls"],
                "slow_bound": a["air_bound"],
                "fast_bound": b["air_bound"],
                "slow_nodes": a["n_nodes"],
                "fast_nodes": b["n_nodes"],
            }
            for s, a, b in family_pairs
        ],
    }
    print(
        f"\n== same-class family: {fam_stats['n_specs']} pairs "
        f"({fam_stats['n_param_pairs']} value-parameter, {fam_stats['n_nworld_pairs']} n-world) =="
    )
    print(f"  nodes slow {fam_stats['nodes_slow']:.1f} -> fast {fam_stats['nodes_fast']:.1f}")
    for p in fam_stats["pairs"]:
        print(
            f"  {p['spec']:14s} {p['slow']:24s} {p['slow_bound']:12s} -> "
            f"{p['fast']:24s} {p['fast_bound']:12s} nodes {p['slow_nodes']:3d}->{p['fast_nodes']:3d}"
        )

    edit_sizes = Counter()
    cat_changes = Counter()
    cat_only = Counter()
    one_change = 0
    examples = []
    n_decoy = 0
    target_cls = Counter()
    for spec, rs in by_spec.items():
        decoys = [r for r in rs if r["decoy"]]
        reals = [r for r in rs if not r["decoy"]]
        if not decoys or not reals:
            continue
        for d in decoys:
            n_decoy += 1
            a = toks_masked(SRC[d["name"]])
            best = None
            for t in reals:
                b = toks_masked(SRC[t["name"]])
                sm = difflib.SequenceMatcher(a=a, b=b, autojunk=False)
                if best is None or sm.ratio() > best[0]:
                    best = (sm.ratio(), t, sm, a, b)
            _, target, sm, a, b = best
            target_cls[target["cls"]] += 1
            ops = [op for op in sm.get_opcodes() if op[0] != "equal"]
            n_tok = sum((i2 - i1) + (j2 - j1) for _tag, i1, i2, j1, j2 in ops)
            edit_sizes[n_tok] += 1
            changed = []
            for _tag, i1, i2, j1, j2 in ops:
                changed += a[i1:i2] + b[j1:j2]
            cats = {categorize(x) for x in changed}
            for c_ in cats:
                cat_changes[c_] += 1
            if len(changed) <= 2:
                one_change += 1
                cat_only[tuple(sorted(cats))] += 1
                if len(examples) < 12:
                    examples.append(
                        {
                            "spec": spec,
                            "decoy": d["name"],
                            "target": target["name"],
                            "changed": changed,
                        }
                    )

    nearmiss = {
        "n_decoys": n_decoy,
        "edit_small": sum(c for k, c in edit_sizes.items() if k <= 2),
        "edit_med": sum(c for k, c in edit_sizes.items() if 3 <= k <= 10),
        "edit_large": sum(c for k, c in edit_sizes.items() if k > 10),
        "categories": dict(cat_changes.most_common()),
        "cat_only": {"|".join(k): v for k, v in cat_only.most_common()},
        "examples": examples,
        "closest_class": dict(target_cls.most_common()),
    }
    print(f"\n== near-miss over {n_decoy} decoys ==")
    print(
        f"  edit <=2: {nearmiss['edit_small']}; 3-10: {nearmiss['edit_med']}; >10: {nearmiss['edit_large']}"
    )
    print(f"  minimal-mutant category sets: {nearmiss['cat_only']}")
    for e in examples:
        print(f"  [{e['spec']}] {e['decoy']} <- {e['target']}: {e['changed']}")

    # ---- clone groups ---------------------------------------------------------------
    groups = defaultdict(list)
    for r in ROWS:
        groups[r["norm_hash"]].append((r["spec"], r["name"], r["decoy"], r["cls"]))
    clone_groups = [[h, m] for h, m in groups.items() if len(m) > 1]
    clones = {"n_groups": len(clone_groups), "uniq_norm": len(groups), "groups": clone_groups}
    print(
        f"\n== clones: {len(clone_groups)} groups, {len(groups)} distinct normalized of {len(ROWS)} =="
    )

    A_rows = [r for r in ROWS if not r["decoy"] and r["cls"] in SLOW_CLS | FAST_CLS]
    Xa = [[r[k] for k in FEATURES] for r in A_rows]
    ya = [1 if r["cls"] in SLOW_CLS else 0 for r in A_rows]
    accA = loo(Xa, ya)
    baseA = base_of(ya)

    B_rows = [r for r in ROWS if r["cls"] == "linear"]
    Xb = [[r[k] for k in FEATURES] for r in B_rows]
    yb = [1 if r["decoy"] else 0 for r in B_rows]
    accB = loo(Xb, yb)
    baseB = base_of(yb)

    specs_both = {
        s
        for s, rs in by_spec.items()
        if any(r["decoy"] and r["cls"] == "linear" for r in rs)
        and any(not r["decoy"] and r["cls"] == "linear" for r in rs)
    }
    B2_rows = [r for r in B_rows if r["spec"] in specs_both]
    Xb2 = [[r[k] for k in FEATURES] for r in B2_rows]
    yb2 = [1 if r["decoy"] else 0 for r in B2_rows]
    accB2 = loo(Xb2, yb2)
    baseB2 = base_of(yb2)

    Cm = [r for _, s, f in family_pairs for r in (s, f)]
    Xc = [[r[k] for k in FEATURES] for r in Cm]
    yc = [1 if r is s else 0 for _, s, f in family_pairs for r in (s, f)]
    accC = loo(Xc, yc)
    baseC = base_of(yc) if yc else None

    predictability = {
        "A": {
            "acc": accA,
            "base": baseA,
            "n": len(ya),
            "desc": "quadratic+ vs fast class, non-decoys",
        },
        "B": {"acc": accB, "base": baseB, "n": len(yb), "desc": "decoy vs correct, linear impls"},
        "B2": {
            "acc": accB2,
            "base": baseB2,
            "n": len(yb2),
            "desc": f"decoy vs correct within the {len(specs_both)} specs having both",
        },
        "C": {
            "acc": accC,
            "base": baseC,
            "n": len(yc),
            "desc": "same-class family: slow vs fast non-decoys",
        },
    }
    print("\n== predictability (LOO depth-3 trees, 10 features) ==")
    for k, v in predictability.items():
        if v["acc"] is not None:
            print(
                f"  {k}) {v['desc']}: acc {v['acc']:.3f} vs baseline {v['base']:.3f} (n={v['n']})"
            )

    # ---- mechanisms: the rewrite-mechanism matrix (mechanisms.py) -------------------
    # Joins the repo's SPEC_MECHANISM table with the slow impls' AIR pattern tags:
    # which pattern resolves to which rewrite family, and whether the table still
    # matches the library (every entry needs a linear non-decoy fast impl).
    from quadfix.mechanisms import SPEC_MECHANISM

    linear_fast = defaultdict(set)  # spec -> names of its subquadratic-or-better non-decoys
    for r in ROWS:
        if not r["decoy"] and r["cls"] in FAST_STRA:
            linear_fast[r["spec"]].add(r["name"])
    # a guarded fast impl keeps its quadratic fallback, so its static class is
    # quadratic: this list is information, not a validity check
    no_linear_fast = sorted(s for s in SPEC_MECHANISM if not linear_fast.get(s))
    missing_specs = sorted(s for s in SPEC_MECHANISM if s not in by_spec)
    unmeasured_linear = sorted(s for s in linear_fast if s not in SPEC_MECHANISM)

    # one row per spec: the union of its slow impls' tags -> its mechanism
    spec_tags = defaultdict(set)
    for r in ROWS:
        if not r["decoy"] and r["cls"] in SLOW_CLS:
            spec_tags[r["spec"]].update(r.get("air_tags", []))
    tag_matrix = defaultdict(lambda: Counter())
    for spec, tags in spec_tags.items():
        mech = SPEC_MECHANISM.get(spec)
        if mech is None:
            continue
        for tag in tags:
            tag_matrix[tag][mech] += 1
    mechanisms = {
        "n_table": len(SPEC_MECHANISM),
        "missing_specs": missing_specs,
        "no_linear_fast": no_linear_fast,
        "unmeasured_linear": unmeasured_linear,
        "tag_matrix": {
            tag: {m: c for m, c in sorted(cnt.items(), key=lambda kv: -kv[1])}
            for tag, cnt in sorted(tag_matrix.items())
        },
    }
    print(
        f"\n== mechanisms: {len(SPEC_MECHANISM)} specs in the table, {len(spec_tags)} with tags =="
    )
    for tag, cnt in sorted(tag_matrix.items()):
        dom, k = cnt.most_common(1)[0]
        total = sum(cnt.values())
        print(f"  {tag:16s} n={total:<3} dominant {dom} {k}/{total}")
    if missing_specs:
        print(f"  WARNING: table specs not in the library: {missing_specs}")
    if no_linear_fast:
        print(
            f"  note: {len(no_linear_fast)} table specs have no subquadratic static class"
            " (guarded fallbacks classify as quadratic)"
        )

    # ---- dump ----------------------------------------------------------------------
    result = {
        "corpus": {
            "n_impls": FEAT["n_impls"],
            "n_ok": FEAT["n_ok"],
            "n_errors": FEAT["n_errors"],
            "n_specs": N_SPECS,
            "n_decoys": N_DECOY,
            "n_nondecoy": N_ND,
        },
        "classes": classes,
        "strata": {k: v for k, v in strata_specs.items()},
        "nest_class": nest_class,
        "hidden": {
            "n_quadratic_nd": n_quadratic_nd,
            "hidden_q": hidden_q,
            "fast_nested": fast_nested,
        },
        "pairs": {
            "n": len(pairs_all),
            "n_strict": len(pairs_strict),
            "specs": [p[0] for p in pairs_all],
            "averages": averages,
            "matrix": {f"{s}|{t}": c for (s, t), c in sorted(matrix.items())},
            "techniques": {t: len(v) for t, v in tech_examples.items()},
            "shapes": {s: len(v) for s, v in shape_examples.items()},
        },
        "family": fam_stats,
        "nearmiss": nearmiss,
        "clones": clones,
        "mechanisms": mechanisms,
        "predictability": predictability,
    }
    Path(A.out).mkdir(parents=True, exist_ok=True)
    (Path(A.out) / "analysis.json").write_text(json.dumps(result, indent=1))
    print(f"\nwrote {Path(A.out) / 'analysis.json'}")


if __name__ == "__main__":
    main()
