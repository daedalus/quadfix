"""Loading and parsing target programs under a line budget."""

from __future__ import annotations

import inspect
import itertools
import sys
from collections.abc import Callable
from dataclasses import dataclass

from .air import COMPREHENSIONS, DEF_TYPES, line_of, own_walk, ts_text, ts_walk
from .common import copy_args

TRACKED_FILES: set[str] = set()


class BudgetExceeded(Exception):
    pass


def trace_run(fn: Callable, args: tuple, budget: int | None = None):
    """Run fn under a line tracer that counts lines executed in ACL-compiled or
    tracked code. Returns (behaviour, line_count); aborts past `budget` lines."""
    count = 0

    def tracer(frame, event, _arg):
        nonlocal count
        name = frame.f_code.co_filename
        if not (name.startswith("<acl:") or name in TRACKED_FILES):
            return None
        if event == "line":
            count += 1
            if budget is not None and count > budget:
                raise BudgetExceeded(f"more than {budget} lines")
        return tracer

    args = copy_args(args)
    prev = sys.gettrace()
    sys.settrace(tracer)
    try:
        result = ("ok", fn(*args))
    except BudgetExceeded:
        result = ("raise", "BudgetExceeded")
    except Exception as exc:  # noqa: BLE001
        result = ("raise", type(exc).__name__)
    finally:
        sys.settrace(prev)
    return result, count


@dataclass
class TargetFunction:
    qualname: str
    node: object
    in_class: bool
    module_level: bool


def discover_functions(tree) -> list[TargetFunction]:
    """Every function/method, with a qualified name, plus <module> if the
    top-level code itself contains loops."""
    found = []

    def visit(node, prefix, in_class, top):
        for child in node.named_children:
            inner = child
            if child.type == "decorated_definition":
                inner = child.child_by_field_name("definition")
            if inner is None:
                continue
            if inner.type == "function_definition":
                name = ts_text(inner.child_by_field_name("name"))
                q = f"{prefix}{name}"
                found.append(TargetFunction(q, inner, in_class, top))
                visit(inner.child_by_field_name("body"), q + ".", False, False)
            elif inner.type == "class_definition":
                name = ts_text(inner.child_by_field_name("name"))
                visit(inner.child_by_field_name("body"), f"{prefix}{name}.", True, False)
            elif inner.type not in COMPREHENSIONS:
                visit(inner, prefix, in_class, top)

    visit(tree.root_node, "", False, True)
    root = tree.root_node
    if any(
        n.type in {"for_statement", "while_statement"} | COMPREHENSIONS
        for c in root.named_children
        if c.type not in DEF_TYPES
        for n in own_walk(c)
    ):
        found.insert(0, TargetFunction("<module>", root, False, True))
    return found


def parse_errors(tree) -> list[str]:
    errors = []
    for n in ts_walk(tree.root_node):
        if n.type == "ERROR" or n.is_missing:
            what = f"missing {n.type!r}" if n.is_missing else "unparsable code"
            errors.append(f"line {line_of(n)}: {what}")
    return errors[:20]


_TARGET_IDS = itertools.count()


def load_target(path: str, src: str):
    """Import the program as a module (not as __main__) and return its namespace."""
    import os
    import types

    TRACKED_FILES.add(path)
    # One name per load: a caller's own `acl_target` or an earlier target
    # keeps its sys.modules entry.
    name = f"acl_target_{next(_TARGET_IDS)}"
    while name in sys.modules:
        name = f"acl_target_{next(_TARGET_IDS)}"
    module = types.ModuleType(name)
    module.__file__ = path
    # dataclasses, typing.get_type_hints and pickle look the defining module
    # up in sys.modules; without this `@dataclass` under `from __future__
    # import annotations` fails to import.
    sys.modules[name] = module
    directory = os.path.dirname(os.path.abspath(path)) if not path.startswith("<") else "."
    if directory not in sys.path:
        sys.path.insert(0, directory)
    try:
        exec(compile(src, path, "exec"), module.__dict__)  # noqa: S102 - opt-in --run
    except BaseException:
        del sys.modules[name]
        raise
    return module.__dict__


def required_arity(fn: Callable) -> int | None:
    try:
        params = inspect.signature(fn).parameters.values()
    except (TypeError, ValueError):
        return None
    if any(p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD) for p in params):
        return None
    return sum(
        1
        for p in params
        if p.default is p.empty and p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)
    )
