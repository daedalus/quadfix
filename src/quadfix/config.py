"""`[tool.quadfix]` in pyproject.toml: defaults for `quadfix analyze` options.

Only options safe to set from a repository are accepted: nothing that runs the
analysed code (`--run`, `--rewrite`, `--prove`) can be turned on from a config file.
"""

from __future__ import annotations

import math
import os
from collections.abc import Callable

import tomllib

PYPROJECT = "pyproject.toml"
TOOL_TABLE = ("tool", "quadfix")


class ConfigError(ValueError):
    """An unreadable config file or an invalid `[tool.quadfix]` value."""


def find_pyproject(start: str) -> str | None:
    """The nearest pyproject.toml in `start` or one of its parents."""
    current = os.path.abspath(start)
    while True:
        candidate = os.path.join(current, PYPROJECT)
        if os.path.isfile(candidate):
            return candidate
        parent = os.path.dirname(current)
        if parent == current:
            return None
        current = parent


def load_table(path: str) -> dict:
    """The `[tool.quadfix]` table of `path`, {} when the file has none."""
    try:
        with open(path, "rb") as fh:
            data = tomllib.load(fh)
    except (OSError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(str(exc)) from exc

    # Walk tool -> quadfix; a non-table on the way (e.g. `[tool] quadfix = 1`) is an error.
    for key in TOOL_TABLE:
        data = data.get(key, {})
        if not isinstance(data, dict):
            raise ConfigError(f"[{'.'.join(TOOL_TABLE)}] must be a table")
    return data


def _positive_int(value: object) -> int:
    # bool is an int subclass: `budget = true` must not read as 1.
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise ConfigError(f"expected a positive integer, got {value!r}")
    return value


def _positive_float(value: object) -> float:
    if isinstance(value, bool) or not isinstance(value, int | float):
        raise ConfigError(f"expected a positive number, got {value!r}")
    if not math.isfinite(value) or value <= 0:
        raise ConfigError(f"expected a positive number, got {value!r}")
    return float(value)


def _size_list(value: object) -> str:
    # [50, 100] -> "50,100", the form the --sizes flag takes.
    if not isinstance(value, list) or not value:
        raise ConfigError(f"expected a non-empty list of positive integers, got {value!r}")
    return ",".join(str(_positive_int(v)) for v in value)


def _str_list(value: object) -> list[str]:
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        raise ConfigError(f"expected a list of strings, got {value!r}")
    return list(value)


# config key -> (argparse dest, converter); keys spell the CLI flags without `--`.
SCHEMA: dict[str, tuple[str, Callable[[object], object]]] = {
    "fail-on": ("fail_on", _str_list),
    "sizes": ("sizes", _size_list),
    "time-sizes": ("time_sizes", _size_list),
    "budget": ("budget", _positive_int),
    "prove-timeout": ("prove_timeout", _positive_float),
}


def config_defaults(table: dict) -> dict:
    """Map a `[tool.quadfix]` table to argparse defaults, e.g. {"budget": 7}."""
    unknown = sorted(set(table) - set(SCHEMA))
    if unknown:
        raise ConfigError(f"unknown key(s) {', '.join(unknown)}; allowed: {', '.join(SCHEMA)}")

    defaults = {}
    for key, value in table.items():
        dest, convert = SCHEMA[key]
        try:
            defaults[dest] = convert(value)
        except ConfigError as exc:
            raise ConfigError(f"{key}: {exc}") from exc
    return defaults
