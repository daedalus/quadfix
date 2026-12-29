"""What a function does besides returning: effects that a replacement would drop."""

from __future__ import annotations

import ast
import builtins
import functools
import random
import sys

from .air import FILL_METHODS, POP_METHODS

MUTATORS = FILL_METHODS | POP_METHODS | {"sort", "reverse", "clear", "write", "writelines"}
LOUD_BUILTINS = {"print", "input", "exec", "eval", "open", "breakpoint", "exit", "quit"}
QUIET_MODULES = {"heapq", "_heapq", "bisect", "_bisect"}  # they change their argument alone
FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)


@functools.lru_cache(maxsize=8)
def _module_functions(src: str) -> dict[str, ast.AST]:
    return {n.name: n for n in ast.parse(src).body if isinstance(n, FUNCTIONS)}


def _root(node) -> str | None:
    """The variable an access starts from: `a[0].b` -> a, `f().b` -> None."""
    while isinstance(node, (ast.Attribute, ast.Subscript, ast.Starred)):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def _targets(node) -> list:
    # quadfix false positive: each nested target belongs to one tuple, visited once: linear.
    if isinstance(node, (ast.Tuple, ast.List)):
        return [t for item in node.elts for t in _targets(item)]
    return [node]


class _Effects:
    """One function's statements, its nested functions included."""

    def __init__(self, fn, functions: dict[str, ast.AST], names: dict, seen: set[str]):
        self.nodes = list(ast.walk(fn))
        self.functions, self.names, self.seen = functions, names | self._imported(), seen
        self.rebound = {n for x in self.nodes if isinstance(x, ast.Global) for n in x.names}
        self.local = self._bound() - self.rebound
        # `log = LOG; log.append(1)` changes LOG
        self.local -= {t.id for t, value in self._aliases() if self._is_outside(value)}

    def _imported(self) -> dict:
        """What imports inside the function bind, of modules loaded already."""
        # quadfix false positive: each imported name belongs to one import: linear.
        found: dict = {}
        for n in self.nodes:
            if isinstance(n, ast.Import):
                found |= {a.asname or a.name: sys.modules.get(a.name) for a in n.names}
            elif isinstance(n, ast.ImportFrom):
                module = sys.modules.get(n.module or "")
                found |= {a.asname or a.name: getattr(module, a.name, None) for a in n.names}
        return found

    def _bound(self) -> set[str]:
        bound = set()
        for n in self.nodes:
            if isinstance(n, ast.arg):
                bound.add(n.arg)
            elif isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                bound.add(n.id)
            elif isinstance(n, ast.ExceptHandler) and n.name:
                bound.add(n.name)
        # the function's own name is not local to it
        bound |= {n.name for n in self.nodes[1:] if isinstance(n, (*FUNCTIONS, ast.ClassDef))}
        return bound

    def _aliases(self) -> list[tuple]:
        return [
            (t, n.value)
            for n in self.nodes
            if isinstance(n, ast.Assign)
            for t in n.targets
            if isinstance(t, ast.Name)
        ]

    def _is_outside(self, node) -> bool:
        root = _root(node)
        return root is not None and root not in self.local

    def _callee(self, func):
        """The object a call reaches, None when it is unknown: `heapq.heappush`."""
        if isinstance(func, ast.Name):
            return self.names.get(func.id, getattr(builtins, func.id, None))
        if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
            return getattr(self.names.get(func.value.id), func.attr, None)
        return None

    def _call(self, n: ast.Call, dropped: bool) -> str | None:
        """`dropped`: the call's result is not used, so it is there for its effect."""
        func = n.func
        if not self._is_outside(func):
            return None
        text = ast.unparse(func)
        if isinstance(func, ast.Name) and func.id in self.functions:
            inner = self._inner(func.id)
            return f"{inner} (in {func.id})" if inner else None

        callee = self._callee(func)
        if getattr(builtins, text, None) is callee is not None:
            return f"calls {text}" if text in LOUD_BUILTINS else None
        if getattr(callee, "__module__", None) in QUIET_MODULES:
            return None
        if isinstance(getattr(callee, "__self__", None), random.Random):
            return None
        mutates = isinstance(func, ast.Attribute) and func.attr in MUTATORS
        return f"calls {text}" if dropped or mutates else None

    def _inner(self, name: str) -> str | None:
        if name in self.seen:
            return None
        self.seen.add(name)
        return _Effects(self.functions[name], self.functions, self.names, self.seen).first()

    def _store(self, target) -> str | None:
        if isinstance(target, ast.Name):
            return f"rebinds {target.id}" if target.id in self.rebound else None
        return f"changes {ast.unparse(target)}" if self._is_outside(target) else None

    def first(self) -> str | None:
        """The first effect in words, None when there is none."""
        # quadfix false positive: reports O(n^2) for nodes x targets, but each target belongs
        # to one statement, and each module function is entered once.
        dropped = {id(n.value) for n in self.nodes if isinstance(n, ast.Expr)}
        for n in self.nodes:
            found = None
            if isinstance(n, ast.Call):
                found = self._call(n, id(n) in dropped)
            elif isinstance(n, (ast.Assign, ast.Delete)):
                stores = [self._store(t) for target in n.targets for t in _targets(target)]
                found = next(filter(None, stores), None)
            elif isinstance(n, (ast.AugAssign, ast.AnnAssign, ast.For)):
                found = next(filter(None, map(self._store, _targets(n.target))), None)
            if found:
                return found
        return None


def outside_effect(src: str, name: str, names: dict, module: str | None = None) -> str | None:
    """The first thing the function `name` in `src` does outside itself and its arguments:
    `CALLS.append(1)`, `print(x)`, `global n; n += 1`, also through a function of `module`
    (default: src). `names` is the namespace it runs in. None when there is none."""
    functions = _module_functions(module or src)
    fn = _module_functions(src)[name]
    return _Effects(fn, functions, names, {name}).first()


__all__ = ["outside_effect"]
