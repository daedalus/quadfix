"""formal/tla: every module parses and every cfg pairs with a module.

TLC runs are too slow for the suite (the sweep is hours); SANY catches the
failure that mattered: a model that never ran because it does not parse.
Set TLA2TOOLS_JAR (or drop tla2tools.jar in formal/tla/) to enable it.
"""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

TLA_DIR = Path(__file__).resolve().parents[1] / "formal" / "tla"
JAR = os.environ.get("TLA2TOOLS_JAR") or str(TLA_DIR / "tla2tools.jar")


def module_of(cfg: Path, modules: list[str]) -> str | None:
    """The longest module name that prefixes the cfg (`X_decoy.cfg` models `X.tla`)."""
    base = cfg.stem
    matches = [m for m in modules if base.startswith(m)]
    return max(matches, key=len) if matches else None


def test_every_cfg_pairs_with_a_module():
    modules = sorted(p.stem for p in TLA_DIR.glob("*.tla"))
    cfgs = sorted(TLA_DIR.glob("*.cfg"))
    assert cfgs
    unmatched = [c.name for c in cfgs if module_of(c, modules) is None]
    assert not unmatched, unmatched


@pytest.mark.skipif(
    not (shutil.which("java") and Path(JAR).is_file()), reason="needs java + tla2tools.jar"
)
@pytest.mark.timeout(600)
def test_every_tla_module_parses():
    # SANY only parses: one JVM per module, a few minutes over the directory
    modules = sorted(TLA_DIR.glob("*.tla"))
    assert modules
    failures = []
    for module in modules:
        result = subprocess.run(
            ["java", "-cp", JAR, "tla2sany.SANY", module.name],
            cwd=TLA_DIR,
            capture_output=True,
            text=True,
        )
        if result.returncode != 0 or "Parse Error" in result.stdout + result.stderr:
            failures.append(module.name)
    assert not failures, failures
