"""tools/tla_coverage.py: library problems and formal/tla headers map onto each other."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import tla_coverage  # noqa: E402

import quadfix.acl as acl  # noqa: E402


def test_every_modeled_spec_exists():
    assert set(tla_coverage.modeled()) <= set(acl.SPECS)


def test_every_model_is_a_real_file():
    models = {m for ms in tla_coverage.modeled().values() for m in ms}
    assert all((tla_coverage.TLA_DIR / f"{m}.tla").is_file() for m in models)


def test_found_by_impl_name_and_by_spec_name():
    hits = tla_coverage.modeled()

    # PowerSwap.tla names both specs and their rolling impls in its header
    assert "PowerSwap" in hits["power_swap_pairs"]
    assert "PowerSwap" in hits["power_swap_ordered"]


def test_decoy_cfg_files_are_not_models():
    models = {m for ms in tla_coverage.modeled().values() for m in ms}

    assert not any(m.endswith("_decoy") for m in models)


def test_unmodeled_spec_is_listed(tmp_path, monkeypatch):
    # falsification: with no .tla files nothing is modeled and every spec is listed
    monkeypatch.setattr(tla_coverage, "TLA_DIR", tmp_path)

    out = tla_coverage.report()

    assert tla_coverage.modeled() == {}
    assert f"0/{len(acl.SPECS)} problems modeled" in out
    assert "  power_swap_pairs" in out


def test_filter_and_cli(capsys):
    assert tla_coverage.main(["power_swap"]) == 0

    out = capsys.readouterr().out
    assert "power_swap_pairs: PowerSwap" in out
    assert "floyd" not in out
    assert "problems modeled" in out


def test_filter_matching_nothing():
    assert tla_coverage.report("no-such-problem").endswith("0/0 problems modeled")


def test_matrix_multiply_has_a_model():
    assert "MatrixMultiply" in tla_coverage.modeled()["matrix_multiply"]
