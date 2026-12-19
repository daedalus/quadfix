"""Tests for conftest's per-test process-state restore."""

from __future__ import annotations

import importlib
import sys

from conftest import stale_modules


def test_regression_installed_modules_survive_restore():
    # numpy 2.x refuses a second import per process: the restore deleted it after
    # test_regression_identify_array_return, and test_tree_pipeline's cp() then failed
    before = set(sys.modules) - {"json"}
    assert "json" not in stale_modules(before)


def test_target_modules_are_still_removed(tmp_path, monkeypatch):
    # control: a module loaded from a --run target's directory is new and goes
    (tmp_path / "process_state_target.py").write_text("X = 1\n")
    monkeypatch.syspath_prepend(str(tmp_path))
    before = set(sys.modules)
    importlib.import_module("process_state_target")
    assert stale_modules(before) == ["process_state_target"]


def test_moduleless_entries_are_removed():
    # adversarial: a sys.modules entry with no __file__ (a namespace or a stub) still goes
    before = set(sys.modules)
    sys.modules["process_state_stub"] = type(sys)("process_state_stub")
    assert stale_modules(before) == ["process_state_stub"]
