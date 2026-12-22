#!/usr/bin/env python3
"""Stage 5 of the quadfix tree-analysis pipeline: self-check.

Validates that the pipeline outputs are present, internally consistent and
report-ready. Exits non-zero (and says so) on any failure, so it can gate CI.

Usage:
    python3 selfcheck.py [--out out]
"""

import argparse
import json
import re
import sys
import tempfile
from pathlib import Path

DEFAULT_OUT = Path(tempfile.gettempdir()) / "quadfix-tree-pipeline"

fails = []
warns = []


def check(cond, msg):
    if not cond:
        fails.append(msg)
    return cond


def warn(cond, msg):
    if not cond:
        warns.append(msg)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    A = ap.parse_args()

    OUT = Path(A.out)

    # ---- features.json --------------------------------------------------------------
    fpath = OUT / "features.json"
    if not check(fpath.exists(), f"missing {fpath}"):
        print("FAIL")
        sys.exit(1)
    F = json.loads(fpath.read_text())

    check(F["n_ok"] > 0, "features.json: no impls parsed")
    check(F["n_errors"] == 0, f"features.json: {F['n_errors']} parse errors")
    warn(F["n_ok"] == F["n_impls"], f"features.json: only {F['n_ok']}/{F['n_impls']} impls parsed")
    check(len(F["rows"]) == F["n_ok"], "features.json: row count mismatch")
    check(
        all(
            {"spec", "name", "decoy", "cls", "air_bound", "norm_hash"} <= set(r) for r in F["rows"]
        ),
        "features.json: rows missing required keys",
    )
    check(F["meta"].get("head"), "features.json: repo HEAD not captured")

    # ---- analysis.json ---------------------------------------------------------------
    apath = OUT / "analysis.json"
    if not check(apath.exists(), f"missing {apath}"):
        print("FAIL")
        sys.exit(1)
    AN = json.loads(apath.read_text())

    required = [
        "corpus",
        "classes",
        "strata",
        "nest_class",
        "pairs",
        "family",
        "nearmiss",
        "clones",
        "predictability",
        "hidden",
    ]
    for k in required:
        check(k in AN, f"analysis.json: missing key '{k}'")

    C = AN["corpus"]
    check(C["n_specs"] > 0, "analysis.json: no specs")
    strata_sum = sum(len(v) for v in AN["strata"].values())
    check(
        strata_sum == C["n_specs"],
        f"analysis.json: strata sum {strata_sum} != n_specs {C['n_specs']}",
    )
    cls_nd = sum(v["nondecoy"] for v in AN["classes"].values())
    cls_dc = sum(v["decoy"] for v in AN["classes"].values())
    check(
        cls_nd == C["n_nondecoy"],
        f"analysis.json: class census non-decoy sum {cls_nd} != {C['n_nondecoy']}",
    )
    check(
        cls_dc == C["n_decoys"],
        f"analysis.json: class census decoy sum {cls_dc} != {C['n_decoys']}",
    )
    nm = AN["nearmiss"]
    check(
        nm["edit_small"] + nm["edit_med"] + nm["edit_large"] == nm["n_decoys"],
        "analysis.json: near-miss edit sizes do not sum to decoy count",
    )
    for k in ["A", "B"]:
        v = AN["predictability"][k]
        check(v["acc"] is not None and 0 <= v["acc"] <= 1, f"analysis.json: experiment {k} invalid")

    # ---- mechanisms (the SPEC_MECHANISM join) ------------------------------------------
    me = AN["mechanisms"]
    check(
        me["n_table"] > 0 and not me["missing_specs"],
        f"analysis.json: mechanism table specs missing from the library: {me['missing_specs']}",
    )
    tag_total = sum(sum(c.values()) for c in me["tag_matrix"].values())
    check(tag_total > 0, "analysis.json: mechanism tag matrix is empty")

    # ---- report.md ---------------------------------------------------------------------
    rpath = OUT / "report.md"
    if not check(rpath.exists(), f"missing {rpath}"):
        print("FAIL")
        sys.exit(1)
    R = rpath.read_text()
    check(len(R) > 2000, "report.md: suspiciously short")
    # the header quotes the HEAD commit subject: its words are no placeholder
    body = R.replace(F["meta"]["head_subject"], "", 1) if F["meta"].get("head_subject") else R
    for pat in ["TODO", "XXX", "待补充", "【", "None |", "| None"]:
        check(pat not in body, f"report.md: leftover placeholder '{pat}'")
    for sec in [
        "## 1.",
        "## 2.",
        "## 3.",
        "## 4.",
        "## 5.",
        "## 6.",
        "## 7.",
        "## 8.",
        "## 9.",
        "## 10.",
        "## 11.",
        "## 12.",
    ]:
        if sec.replace("## 5.", "## 5.") == "## 5." and not AN["family"]["n_specs"]:
            continue  # family section is conditional
        check(sec in R, f"report.md: missing section '{sec}'")
    check(
        f"{C['n_impls']} `[[impl]]` entries" in R, "report.md: impl count missing from corpus line"
    )
    check(f"{C['n_specs']} problem specs" in R, "report.md: spec count missing from corpus line")
    check(f"{C['n_decoys']} decoys" in R, "report.md: decoy count missing from corpus line")
    check(not re.search(r"\| (nan|NaN|-?inf) \|", R), "report.md: NaN or inf in a table")

    # ---- rref.json: grammar laws (rref stage; optional) --------------------------------
    # A law broken by any impl, or one that checked nothing, means a broken extractor
    laws_line = None
    rrpath = OUT / "rref.json"
    if rrpath.exists():
        RR = json.loads(rrpath.read_text())
        laws = RR.get("laws", {})
        check(laws, "rref.json: no grammar laws checked")
        for name, law in laws.items():
            check(
                law["checked"] == RR["n_impls"] > 0,
                f"rref.json: law '{name}' checked {law['checked']} of {RR['n_impls']} impls",
            )
            check(law["support"] > 0, f"rref.json: law '{name}' counts nothing in any impl")
            check(
                not law["violations"], f"rref.json: law '{name}' broken by {law['violations'][:5]}"
            )
            check(f"| {name} |" in R, f"report.md: law '{name}' missing from §10")
        for enc, e in RR["encodings"].items():
            check(e["features"]["unverified"] == 0, f"rref.json: {enc} has unverified relations")
        laws_line = f"grammar laws: {len(laws)} hold on {RR['n_impls']} impls"
    else:
        warn(False, "rref.json missing: grammar laws not checked")

    # ---- tensor.json: CP / Tucker summary (tensor stage; optional) ---------------------
    tnpath = OUT / "tensor.json"
    if tnpath.exists():
        TN = json.loads(tnpath.read_text())
        for enc, e in TN["encodings"].items():
            for rank, s in e["ranks"].items():
                check(
                    0 <= s["fit"] <= 1,
                    f"tensor.json: {enc} rank {rank} fit {s['fit']} outside [0, 1]",
                )
                check(
                    0 <= s["acc"] <= 1,
                    f"tensor.json: {enc} rank {rank} accuracy {s['acc']} outside [0, 1]",
                )
            check(str(e["chosen_rank"]) in e["ranks"], f"tensor.json: {enc} chosen rank not swept")
            check(f"| {enc} | {e['chosen_rank']} |" in R, f"report.md: {enc} missing from §11")
    else:
        warn(False, "tensor.json missing: tensor decomposition not checked")

    # ---- coverage.json: spec coverage (coverage stage; optional) ------------------------
    cvpath = OUT / "coverage.json"
    if cvpath.exists():
        CV = json.loads(cvpath.read_text())
        check(CV["n_impls"] == len(CV["impls"]) > 0, "coverage.json: impl count mismatch")
        for r in CV["impls"]:
            missed = {n for n, _text in r["missed"]}
            check(
                len(missed) <= r["lines"], f"coverage.json: {r['name']} misses more than its lines"
            )
            check(
                {n for n, _text in r["hot"]} <= missed,
                f"coverage.json: {r['name']} has a hot line a spec case runs",
            )
        check("## 12. Spec coverage" in R, "report.md: §12 spec coverage missing")
    else:
        warn(False, "coverage.json missing: spec coverage not checked")

    # ---- crosscheck.json: AIR bound vs counted lines (crosscheck stage; optional) --------
    xcpath = OUT / "crosscheck.json"
    if xcpath.exists():
        XC = json.loads(xcpath.read_text())
        check(XC["n_impls"] == len(XC["impls"]) > 0, "crosscheck.json: impl count mismatch")
        check(
            sum(XC["counts"].values()) == XC["n_impls"], "crosscheck.json: verdicts do not add up"
        )
        check("## 13. Bound cross-check" in R, "report.md: §13 bound cross-check missing")
    else:
        warn(False, "crosscheck.json missing: bounds not cross-checked")

    # ---- verdict -----------------------------------------------------------------------
    print(f"features: {C['n_impls']} impls, {C['n_specs']} specs, {C['n_decoys']} decoys")
    print("strata: " + ", ".join(f"{k}={len(v)}" for k, v in AN["strata"].items()))
    print(f"report.md: {len(R)} bytes")
    if laws_line and not fails:
        print(laws_line)
    if warns:
        print("WARNINGS:")
        for m in warns:
            print("  -", m)
    if fails:
        print("FAILURES:")
        for m in fails:
            print("  -", m)
        print("SELF-CHECK: FAIL")
        sys.exit(1)
    print("SELF-CHECK: PASS")


if __name__ == "__main__":
    main()
