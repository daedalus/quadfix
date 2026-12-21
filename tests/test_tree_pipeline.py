"""Tests for tools/tree_pipeline: static analysis of the library's impl trees."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PIPE = ROOT / "tools" / "tree_pipeline"
LIBRARY = ROOT / "src" / "quadfix" / "library.toml"


def run(script, *args):
    return subprocess.run(
        [sys.executable, str(PIPE / script), *args], capture_output=True, text=True, check=False
    )


@pytest.fixture(scope="module")
def out(tmp_path_factory):
    """Run extract, analyze and report once into a scratch directory."""
    d = tmp_path_factory.mktemp("tree_pipeline")
    for script, args in (
        ("extract_features.py", ["--repo", str(ROOT), "--out", str(d)]),
        (
            "analyze.py",
            ["--features", str(d / "features.json"), "--repo", str(ROOT), "--out", str(d)],
        ),
        ("report.py", ["--out", str(d)]),
    ):
        r = run(script, *args)
        assert r.returncode == 0, r.stderr
    return d


def library_impls():
    with open(LIBRARY, "rb") as fh:
        return tomllib.load(fh)["impl"]


def test_selfcheck_passes_on_untouched_output(out):
    """Control: the gate accepts the unmodified outputs."""
    r = run("selfcheck.py", "--out", str(out))
    assert r.returncode == 0, r.stdout + r.stderr


def test_features_cover_every_impl_and_decoy(out):
    """Equivalence: counts derive from library.toml, not from the pipeline."""
    feats = json.loads((out / "features.json").read_text())
    impls = library_impls()
    assert feats["n_errors"] == 0
    assert feats["n_impls"] == len(impls)
    assert {r["name"] for r in feats["rows"]} == {e["name"] for e in impls}
    assert sum(r["decoy"] for r in feats["rows"]) == sum(1 for e in impls if e["decoy"])


def test_strata_partition_the_specs(out):
    """Every spec lands in exactly one stratum."""
    an = json.loads((out / "analysis.json").read_text())
    specs = [s for members in an["strata"].values() for s in members]
    assert len(specs) == len(set(specs))
    assert set(specs) == {e["spec"] for e in library_impls()}


def test_selfcheck_fails_on_corrupted_strata(out, tmp_path):
    """Falsification: dropping a spec from a stratum must trip the gate."""
    for name in ("features.json", "analysis.json", "report.md"):
        (tmp_path / name).write_text((out / name).read_text())
    an = json.loads((tmp_path / "analysis.json").read_text())
    stratum = next(k for k, v in an["strata"].items() if v)
    an["strata"][stratum] = an["strata"][stratum][1:]
    (tmp_path / "analysis.json").write_text(json.dumps(an))
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0


def test_selfcheck_fails_on_missing_outputs(tmp_path):
    """Adversarial: an empty output directory fails, it does not crash."""
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0
    assert "Traceback" not in r.stderr


def test_selfcheck_fails_on_placeholder_in_report(out, tmp_path):
    """Adversarial: a report with an unrendered placeholder is rejected."""
    for name in ("features.json", "analysis.json"):
        (tmp_path / name).write_text((out / name).read_text())
    (tmp_path / "report.md").write_text((out / "report.md").read_text() + "\nTODO\n{missing}\n")
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0


def _with_subject(out, tmp_path, subject):
    # copy the outputs with the HEAD commit subject swapped for `subject`
    for name in ("analysis.json", "report.md"):
        (tmp_path / name).write_text((out / name).read_text())
    feats = json.loads((out / "features.json").read_text())
    old = feats["meta"]["head_subject"]
    feats["meta"]["head_subject"] = subject
    (tmp_path / "features.json").write_text(json.dumps(feats))
    report = (tmp_path / "report.md").read_text()
    assert old in report
    (tmp_path / "report.md").write_text(report.replace(old, subject, 1))


def test_regression_todo_in_commit_subject_is_no_placeholder(out, tmp_path):
    """The report header quotes the HEAD commit subject: "Clarify the TODO rule"
    there failed the gate on master though nothing was left unrendered."""
    _with_subject(out, tmp_path, "Clarify the TODO rule in AGENTS.md")
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode == 0, r.stdout + r.stderr


def test_regression_todo_in_subject_control_body(out, tmp_path):
    """Control: with the same subject, a TODO in the report body still fails."""
    _with_subject(out, tmp_path, "Clarify the TODO rule in AGENTS.md")
    with open(tmp_path / "report.md", "a") as fh:
        fh.write("\nTODO\n")
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0


def test_regression_default_out_is_outside_repo(tmp_path):
    """AGENTS.md rule 14: with no --out, output goes to the temp dir, never the source dir."""
    cwd = tmp_path / "cwd"
    cwd.mkdir()
    env = {**os.environ, "TMPDIR": str(tmp_path)}
    r = subprocess.run(
        [sys.executable, str(PIPE / "extract_features.py")],
        capture_output=True,
        text=True,
        check=False,
        cwd=cwd,
        env=env,
    )
    assert r.returncode == 0, r.stderr
    assert (tmp_path / "quadfix-tree-pipeline" / "features.json").exists()
    assert not (cwd / "out").exists()
    assert not (ROOT / "out").exists()


def test_mechanism_matrix_joins_the_table_with_tags(out):
    """The mechanisms stage: the SPEC_MECHANISM join over slow-impl tags."""
    an = json.loads((out / "analysis.json").read_text())
    me = an["mechanisms"]
    assert me["n_table"] >= len(an["strata"]["optimizable"])
    assert me["missing_specs"] == []  # no table entry dangles
    assert me["tag_matrix"], "the matrix must not be empty"
    # membership is the strongest signal in the corpus: it resolves to the
    # indexed set/dict family
    assert me["tag_matrix"]["membership"]["an indexed set/dict pass"] >= 1


def test_selfcheck_fails_on_dangling_table_entry(out, tmp_path):
    """Falsification: a table spec absent from the library must trip the gate."""
    for name in ("features.json", "analysis.json", "report.md"):
        (tmp_path / name).write_text((out / name).read_text())
    an = json.loads((tmp_path / "analysis.json").read_text())
    an["mechanisms"]["missing_specs"] = ["no_such_spec"]
    (tmp_path / "analysis.json").write_text(json.dumps(an))
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0
    assert "missing from the library" in r.stdout


# -- best_split: one sorted sweep per feature, not a rescan per threshold -----

SPLIT_SEEDS = range(40)
SPLIT_LABELS = ("slow", "fast", "decoy")


def _analyze_functions(*names):
    # Load analyze.py's functions (helpers too) without running its module-level pipeline.
    import ast
    import math
    from collections import Counter

    tree = ast.parse((PIPE / "analyze.py").read_text(encoding="utf-8"))
    defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    scope = {"Counter": Counter, "math": math}
    exec(compile(ast.Module(defs, []), "analyze.py", "exec"), scope)  # noqa: S102 - repo source
    return [scope[n] for n in names]


def _best_split_rescan(entropy, X, y, idxs):
    # Reference: the original split search, every threshold rescans every row.
    n = len(idxs)
    base = entropy([y[i] for i in idxs])
    best = None
    for fi in range(len(X[0])):
        for v in sorted({X[i][fi] for i in idxs}):
            left = [i for i in idxs if X[i][fi] <= v]
            right = [i for i in idxs if X[i][fi] > v]
            if not left or not right:
                continue
            e = len(left) / n * entropy([y[i] for i in left]) + len(right) / n * entropy(
                [y[i] for i in right]
            )
            gain = base - e
            if best is None or gain > best[0]:
                best = (gain, fi, v)
    return best


def _split_case(rng):
    # Small value ranges force ties; a constant column and a lone row are in range.
    rows = rng.randint(1, 14)
    X = [[rng.randint(0, 3), rng.random(), 7] for _ in range(rows)]
    y = [rng.choice(SPLIT_LABELS[: rng.randint(1, 3)]) for _ in range(rows)]
    idxs = rng.sample(range(rows), rng.randint(1, rows))
    return X, y, idxs


@pytest.mark.parametrize("seed", SPLIT_SEEDS)
def test_best_split_matches_rescan(seed):
    import random

    entropy, best_split = _analyze_functions("entropy", "best_split")
    X, y, idxs = _split_case(random.Random(seed))
    want = _best_split_rescan(entropy, X, y, idxs)
    # control: the reference agrees with itself
    assert _best_split_rescan(entropy, X, y, list(idxs)) == want
    assert best_split(X, y, idxs) == want  # bit-identical gain, same tie-break


def test_best_split_no_split_for_one_value():
    # Adversarial: every row equal on every feature leaves no threshold.
    _entropy, best_split = _analyze_functions("entropy", "best_split")
    assert best_split([[1, 2], [1, 2]], [0, 1], [0, 1]) is None


def test_regression_best_split_linear_per_threshold():
    # The rescan needs ~22 s here (thresholds x rows), over the test timeout.
    _entropy, best_split = _analyze_functions("entropy", "best_split")
    n = 10_000
    X = [[i, n - i] for i in range(n)]
    y = [i * 2 >= n for i in range(n)]
    assert best_split(X, y, list(range(n)))[1:] == (0, n // 2 - 1)


# -- fingerprint stage: near-duplicates by type x loop-depth -------------------
@pytest.fixture(scope="module")
def fp(tmp_path_factory):
    d = tmp_path_factory.mktemp("fingerprint")
    r = run("fingerprint.py", "--repo", str(ROOT), "--out", str(d), "--coverage")
    assert r.returncode == 0, r.stderr
    return json.loads((d / "fingerprints.json").read_text())


def test_fingerprint_control_self_distance_is_zero(fp):
    """Control (Rule 19): an impl against itself is at distance 0."""
    assert fp["self_distance_max"] < 1e-9


def test_fingerprint_covers_every_impl_pair(fp):
    """Equivalence: counts derive from library.toml, not from the stage."""
    n = len(library_impls())
    assert fp["n_impls"] == n
    assert fp["n_pairs"] == n * (n - 1) // 2


def test_fingerprint_pairs_are_near_and_clusters_exclude_decoys(fp):
    decoys = {e["name"] for e in library_impls() if e["decoy"]}
    assert all(p["d"] < fp["threshold"] for p in fp["pairs"])
    assert not any(set(c["members"]) & decoys for c in fp["clusters"])


def test_fingerprint_close_pairs_share_code(fp):
    """Adversarial: close fingerprints must mean close code, by an independent
    measure (masked tokens), not only close by construction."""
    assert fp["check"]["close_median"] > fp["check"]["random_median"]


def test_fingerprint_coverage_finds_the_hoist_family(fp):
    """The rescan specs the hoist sketch solves are reported as covered."""
    cov = {s: c["coverage"][s] for c in fp["clusters"] if "coverage" in c for s in c["coverage"]}
    assert all("hoist" in cov[s] for s in ("centered", "normalized") if s in cov)
    assert {c["covered"] for c in fp["clusters"] if "covered" in c} <= {"all", "partial", "none"}


def test_fingerprint_zero_threshold_finds_nothing(tmp_path):
    """Falsification: no pair is closer than distance 0."""
    r = run("fingerprint.py", "--repo", str(ROOT), "--out", str(tmp_path), "--threshold", "0")
    assert r.returncode == 0, r.stderr
    data = json.loads((tmp_path / "fingerprints.json").read_text())
    assert data["pairs"] == [] and data["clusters"] == []


# -- spectral stage: SVD/PCA/HOSVD of the impl cube ----------------------------
def _spectral(features, out):
    r = run("spectral.py", "--features", str(features), "--out", str(out))
    assert r.returncode == 0, r.stderr
    return _strict_json(out / "spectral.json")


@pytest.fixture(scope="module")
def spectral(out, tmp_path_factory):
    """One run over the whole library, shared: the stage takes seconds."""
    return _spectral(out / "features.json", tmp_path_factory.mktemp("spectral"))


def test_spectral_reports_every_encoding(out, spectral):
    sp = spectral
    assert sp["n_impls"] == json.loads((out / "features.json").read_text())["n_ok"]
    assert set(sp["encodings"]) == {"transition_raw", "transition_unit", "depth_raw", "depth_unit"}
    for enc in sp["encodings"].values():
        assert enc["shape"][0] == sp["n_impls"]
        assert 0.0 <= enc["slow_fast_acc"] <= 1.0


def _strict_json(path):
    # NaN or Infinity in the output is a bug: json would write invalid JSON
    def refuse(token):
        raise ValueError(f"non-finite value {token} in {path.name}")

    return json.loads(path.read_text(), parse_constant=refuse)


def test_spectral_transposed_types_as_samples(spectral):
    sp = spectral
    for name, enc in sp["encodings"].items():
        t = enc["transposed"]
        assert 1 <= t["types_pcs_for_90"] <= sp["n_types"], name
        assert sum(t["types_explained"]) <= 1.0 + 1e-9, name
        assert len(t["type_pc1"]["high"]) >= 1 and len(t["type_pc1"]["low"]) >= 1, name
        assert all(0.0 <= a <= 1.0 for a in t["type_reduced_acc"].values()), name
    # falsification: every impl has one function_definition holding one parameters
    # node, at depth 0, so with types as samples their depth profiles are identical
    pairs = sp["encodings"]["depth_raw"]["transposed"]["similar_types"]
    assert [1.0, "function_definition", "parameters"] in pairs
    # the depth levels as samples: a symmetric cosine matrix, each level like itself
    cos = sp["encodings"]["depth_raw"]["transposed"]["last_mode_cosine"]
    assert all(cos[i][i] == 1.0 for i in range(len(cos)))
    assert all(cos[i][j] == cos[j][i] for i in range(len(cos)) for j in range(len(cos)))


def test_spectral_transposed_empty_depth_level_is_not_nan(out, tmp_path):
    # adversarial: impls nested at most one loop deep leave the deepest depth
    # level empty; its cosine row must be 0, not NaN (invalid JSON)
    rows = json.loads((out / "features.json").read_text())["rows"]
    shallow = [r for r in rows if "cls" in r and r["loop_nest"] <= 1]
    sub = tmp_path / "features.json"
    sub.write_text(json.dumps({"rows": shallow}))
    r = run("spectral.py", "--features", str(sub), "--out", str(tmp_path))
    assert r.returncode == 0, r.stderr
    cos = _strict_json(tmp_path / "spectral.json")["encodings"]["depth_raw"]["transposed"][
        "last_mode_cosine"
    ]
    assert cos[-1] == [0.0] * len(cos)  # precondition: nothing reaches the last level


def test_spectral_lda_beats_loop_nest_with_specs_held_out(spectral):
    encodings = spectral["encodings"]
    d = encodings["depth_unit"]["spec_out"]
    assert d["wins"] > d["losses"]  # impls only LDA gets right vs only loop_nest >= 2
    assert d["lda"] > d["centroid"]
    # control: the same classifier on shuffled labels must fall to chance
    for name, enc in encodings.items():
        assert abs(enc["spec_out"]["lda_shuffled"] - 0.5) < 0.1, name
        assert 1 <= enc["parallel_pcs"] <= enc["shape"][0], name


def _constant_impls(rows, n):
    return [r for r in rows if r.get("cls") == "constant" and not r["decoy"]][:n]


def test_spectral_spec_out_single_class_is_finite(out, tmp_path):
    # adversarial: no slow impl to learn from: predict the only class, no NaN
    rows = _constant_impls(json.loads((out / "features.json").read_text())["rows"], 12)
    sub = tmp_path / "features.json"
    sub.write_text(json.dumps({"rows": rows}))
    for enc in _spectral(sub, tmp_path)["encodings"].values():
        assert enc["spec_out"]["lda"] == 1.0


# -- rref stage: exact Gaussian elimination on the impl cube --------------------
def _rref(features, out):
    r = run("rref.py", "--features", str(features), "--out", str(out))
    assert r.returncode == 0, r.stderr
    return _strict_json(out / "rref.json")


def test_rref_reports_every_encoding(out, tmp_path):
    rr = _rref(out / "features.json", tmp_path)
    assert set(rr["encodings"]) == {"transition", "depth"}
    for name, enc in rr["encodings"].items():
        for mode in enc["modes"]:
            assert 1 <= mode["energy_rank"] <= mode["exact_rank"] <= min(mode["shape"]), name
        assert enc["features"]["unverified"] == 0, name
        assert enc["duplicates"] == rr["n_impls"] - enc["distinct"], name
        assert enc["features"]["laws"] + enc["features"]["coincidences"] == len(
            enc["features"]["relations"]
        )
    # falsification: one parameters node per function_definition, by the grammar,
    # so elimination must find the pair as an exact relation
    laws = {r["lhs"]: r["rhs"] for r in rr["encodings"]["depth"]["type_totals"]["relations"]}
    assert laws["parameters"] == {"function_definition": "1"}
    assert laws["string_end"] == {"string": "1"}
    assert 0.0 <= rr["encodings"]["depth"]["layer_rank"]["acc"]["3"] <= 1.0


def test_rref_duplicated_impls_keep_the_rank(out, tmp_path):
    # adversarial: every impl twice adds no direction; each copy is a duplicate
    # (every 8th impl: two runs fit the per-test timeout)
    rows = [r for r in json.loads((out / "features.json").read_text())["rows"] if "cls" in r][::8]
    once, twice = tmp_path / "once", tmp_path / "twice"
    for d, rs in ((once, rows), (twice, rows + rows)):
        d.mkdir()
        (d / "features.json").write_text(json.dumps({"rows": rs}))
    a, b = _rref(once / "features.json", once), _rref(twice / "features.json", twice)
    for name in a["encodings"]:
        ra = [m["exact_rank"] for m in a["encodings"][name]["modes"]]
        assert [m["exact_rank"] for m in b["encodings"][name]["modes"]] == ra
        assert b["encodings"][name]["distinct"] == a["encodings"][name]["distinct"]
        assert b["encodings"][name]["duplicates"] == b["n_impls"] - a["encodings"][name]["distinct"]


def test_rref_single_impl_is_finite(out, tmp_path):
    # adversarial: one impl: rank <= 1, constant loop_nest must not give a NaN correlation
    rows = [r for r in json.loads((out / "features.json").read_text())["rows"] if "cls" in r]
    sub = tmp_path / "features.json"
    sub.write_text(json.dumps({"rows": rows[:1]}))
    rr = _rref(sub, tmp_path)
    assert rr["n_impls"] == 1
    assert all(m["exact_rank"] <= 1 for e in rr["encodings"].values() for m in e["modes"][:1])


@pytest.fixture(scope="module")
def laws_out(out, tmp_path_factory):
    """The stage outputs plus rref.json, for the grammar-law gate."""
    d = tmp_path_factory.mktemp("laws")
    for name in ("features.json", "analysis.json", "report.md"):
        (d / name).write_text((out / name).read_text())
    _rref(d / "features.json", d)
    r = run("report.py", "--out", str(d))
    assert r.returncode == 0, r.stderr
    return d


def _laws_gate(d, edit):
    # selfcheck on a copy of d whose rref.json went through edit(rref)
    rr = json.loads((d / "rref.json").read_text())
    edit(rr)
    (d / "rref.json").write_text(json.dumps(rr))
    return run("selfcheck.py", "--out", str(d))


def test_rref_grammar_laws_hold(laws_out):
    rr = _strict_json(laws_out / "rref.json")
    assert len(rr["laws"]) >= 1
    for name, law in rr["laws"].items():
        assert law["violations"] == [], name
        assert law["checked"] == rr["n_impls"], name
        assert law["support"] >= 1, name  # the law counts something: it can fail


def test_selfcheck_passes_with_grammar_laws(laws_out):
    """Control: the gate accepts the untouched laws and says it checked them."""
    r = run("selfcheck.py", "--out", str(laws_out))
    assert r.returncode == 0, r.stdout + r.stderr
    assert "grammar laws" in r.stdout


def test_selfcheck_fails_on_broken_grammar_law(laws_out, tmp_path):
    """Falsification: one impl violating one law trips the gate."""
    for f in laws_out.iterdir():
        (tmp_path / f.name).write_text(f.read_text())
    law = next(iter(json.loads((laws_out / "rref.json").read_text())["laws"]))
    r = _laws_gate(tmp_path, lambda rr: rr["laws"][law]["violations"].append("some_impl"))
    assert r.returncode != 0
    assert law in r.stdout


@pytest.mark.parametrize(
    "edit",
    [
        lambda rr: rr.update(laws={}),
        lambda rr: [law.update(support=0) for law in rr["laws"].values()],
        lambda rr: [law.update(checked=0) for law in rr["laws"].values()],
    ],
    ids=["no-laws", "zero-support", "nothing-checked"],
)
def test_selfcheck_fails_on_vacuous_laws(laws_out, tmp_path, edit):
    """Adversarial: laws that checked nothing do not pass the gate."""
    for f in laws_out.iterdir():
        (tmp_path / f.name).write_text(f.read_text())
    assert _laws_gate(tmp_path, edit).returncode != 0


def test_report_lists_every_grammar_law(laws_out):
    rr = json.loads((laws_out / "rref.json").read_text())
    report = (laws_out / "report.md").read_text()
    assert "## 10. Grammar laws" in report
    assert all(f"| {name} |" in report for name in rr["laws"])
    assert f"All {len(rr['laws'])} laws hold on {rr['n_impls']} impls." in report


def test_report_shows_a_broken_grammar_law(laws_out, tmp_path):
    """Falsification: a violation in rref.json is named in the report."""
    for f in laws_out.iterdir():
        (tmp_path / f.name).write_text(f.read_text())
    rr = json.loads((tmp_path / "rref.json").read_text())
    law = next(iter(rr["laws"]))
    rr["laws"][law]["violations"] = ["some_impl"]
    (tmp_path / "rref.json").write_text(json.dumps(rr))
    assert run("report.py", "--out", str(tmp_path)).returncode == 0
    report = (tmp_path / "report.md").read_text()
    assert "`some_impl`" in report
    assert f"1 of {len(rr['laws'])} laws broken" in report


def test_report_without_rref_says_laws_unchecked(out):
    """Adversarial: no rref.json renders the section as unchecked, it does not crash."""
    assert "grammar laws not checked" in (out / "report.md").read_text()


def test_selfcheck_fails_on_law_missing_from_report(laws_out, tmp_path):
    """Falsification: a law in rref.json but not in report.md trips the gate."""
    for f in laws_out.iterdir():
        (tmp_path / f.name).write_text(f.read_text())
    law = next(iter(json.loads((laws_out / "rref.json").read_text())["laws"]))
    report = (tmp_path / "report.md").read_text()
    (tmp_path / "report.md").write_text(report.replace(f"| {law} |", "| dropped |"))
    r = run("selfcheck.py", "--out", str(tmp_path))
    assert r.returncode != 0
    assert law in r.stdout


# -- tensor stage: nonnegative CP and Tucker of the impl cube -------------------
@pytest.fixture(scope="module")
def cp():
    """tools/tree_pipeline/cp.py loaded by path: sys.path stays untouched."""
    import importlib.util

    np = pytest.importorskip("numpy")
    spec = importlib.util.spec_from_file_location("tree_pipeline_cp", PIPE / "cp.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, np


def _planted(np, rank, shape=(30, 12, 8), seed=0):
    # an exact nonnegative rank-`rank` tensor and its factors
    rng = np.random.default_rng(seed)
    factors = [rng.random((s, rank)) for s in shape]
    return np.einsum("ir,jr,kr->ijk", *factors), factors


def test_cp_congruence_control(cp):
    """Control: factors match themselves, also with components permuted."""
    m, np = cp
    _, f = _planted(np, 3)
    assert m.congruence(f, f) == pytest.approx(1.0)
    assert m.congruence(f, [x[:, ::-1] for x in f]) == pytest.approx(1.0)
    _, other = _planted(np, 3, seed=1)
    assert m.congruence(f, other) < 1.0


def test_cp_recovers_planted_rank(cp):
    """Falsification: an exact rank-2 tensor fits at rank 2 and its core is diagonal."""
    m, np = cp
    x, planted = _planted(np, 2)
    f, fit = m.ncp_hals(x, 2, seed=0, iters=500)
    assert fit > 0.99
    assert m.corcondia(x, f) > 90
    assert m.congruence(f, planted) > 0.99
    assert m.tucker_fit(x, (2, 2, 2)) > 0.99


@pytest.mark.parametrize("fill", [0.0, 1.0], ids=["zeros", "all-equal"])
def test_cp_degenerate_tensor_is_finite(cp, fill):
    """Adversarial: an all-zero or all-equal tensor gives finite fits, no NaN."""
    m, np = cp
    x = np.full((5, 4, 3), fill)
    f, fit = m.ncp_hals(x, 2, seed=0, iters=50)
    assert np.isfinite(fit) and np.isfinite(m.corcondia(x, f))
    assert fit == pytest.approx(1.0, abs=1e-2)
    assert np.isfinite(m.tucker_fit(x, (1, 1, 1)))


def _tensor(features, out, *extra):
    r = run("tensor.py", "--features", str(features), "--out", str(out), "--iters", "40", *extra)
    assert r.returncode == 0, r.stderr
    return _strict_json(out / "tensor.json")


@pytest.fixture(scope="module")
def tensor_out(out, tmp_path_factory):
    """The stage outputs plus tensor.json on every 8th impl (fits the per-test timeout)."""
    d = tmp_path_factory.mktemp("tensor")
    for name in ("analysis.json", "report.md"):
        (d / name).write_text((out / name).read_text())
    feat = json.loads((out / "features.json").read_text())
    feat["rows"] = [r for r in feat["rows"] if "cls" in r][::8]
    (d / "features.json").write_text(json.dumps(feat))
    _tensor(d / "features.json", d)
    (d / "features.json").write_text((out / "features.json").read_text())
    r = run("report.py", "--out", str(d))
    assert r.returncode == 0, r.stderr
    return d


def test_tensor_reports_every_encoding(tensor_out):
    t = _strict_json(tensor_out / "tensor.json")
    assert set(t["encodings"]) == {"transition", "depth"}
    for name, enc in t["encodings"].items():
        assert enc["shape"][0] == t["n_impls"], name
        ranks = enc["ranks"]
        assert ranks["1"]["corcondia"] >= 99, name  # a rank-1 core is trivially consistent
        assert all(0.0 <= r["fit"] <= 1.0 and 0.0 <= r["acc"] <= 1.0 for r in ranks.values())
        assert str(enc["chosen_rank"]) in ranks, name
        assert 0.0 <= enc["stability"] <= 1.0 + 1e-9, name
        assert enc["tucker_fit"] >= enc["chosen_fit"] - 1e-3, name  # Tucker contains CP
        assert len(enc["components"]) == enc["chosen_rank"], name


def test_report_shows_tensor_section(tensor_out):
    t = json.loads((tensor_out / "tensor.json").read_text())
    report = (tensor_out / "report.md").read_text()
    assert "## 11. Tensor decomposition" in report
    for name, enc in t["encodings"].items():
        assert f"| {name} | {enc['chosen_rank']} |" in report


def test_report_without_tensor_says_not_run(out):
    """Adversarial: no tensor.json renders the section as not run, it does not crash."""
    assert "tensor decomposition not run" in (out / "report.md").read_text()


def test_selfcheck_passes_with_tensor(tensor_out):
    """Control: the gate accepts the untouched tensor.json."""
    r = run("selfcheck.py", "--out", str(tensor_out))
    assert r.returncode == 0, r.stdout + r.stderr


@pytest.mark.parametrize(
    "edit",
    [
        lambda t: t["encodings"]["depth"]["ranks"]["1"].update(fit=1.5),
        lambda t: t["encodings"]["depth"].update(chosen_rank=99),
    ],
    ids=["fit-above-1", "chosen-rank-unswept"],
)
def test_selfcheck_fails_on_corrupted_tensor(tensor_out, tmp_path, edit):
    """Falsification: an impossible fit or an unswept chosen rank trips the gate."""
    for f in tensor_out.iterdir():
        (tmp_path / f.name).write_text(f.read_text())
    t = json.loads((tmp_path / "tensor.json").read_text())
    edit(t)
    (tmp_path / "tensor.json").write_text(json.dumps(t))
    assert run("selfcheck.py", "--out", str(tmp_path)).returncode != 0
