"""Functions seen as plain ones over plain lists: a method that ignores its
receiver, and a function that reads one attribute of each item (items[i].price)."""

from __future__ import annotations

import functools
import inspect
import types
from collections.abc import Callable
from typing import Any

from .air import is_store, is_variable, param_names, ts_text, ts_walk

COLUMN_SUFFIX = "_column"
SCOPES = {"function_definition", "lambda", "class_definition"}
WHOLE_CLASS = {"super", "__class__"}  # reach the receiver without naming it


class NoReceiver:
    """Stands in for `self` or `cls`: only for methods that never read it."""


# --------------------------------------------------------------------- methods


def ignores_receiver(fn_node) -> bool:
    """Does the body never mention the first parameter?"""
    params = param_names(fn_node)
    if not params:
        return False
    reached = {params[0], *WHOLE_CLASS}
    body = fn_node.child_by_field_name("body")
    return not any(n.type == "identifier" and ts_text(n) in reached for n in ts_walk(body))


def find_method(namespace: dict, qualname: str) -> tuple[types.FunctionType | None, int]:
    """(function, receiver parameters: 0 or 1) for `Class.method`; None for what is
    not a plain, static or class method (a property, a closure)."""
    *owners, name = qualname.split(".")
    scope: Any = namespace
    for owner in owners:
        cls = scope.get(owner)
        if not isinstance(cls, type):
            return None, 0
        scope = vars(cls)
    found = scope.get(name)
    if isinstance(found, staticmethod):
        fn, receivers = found.__func__, 0
    elif isinstance(found, classmethod):
        fn, receivers = found.__func__, 1
    else:
        fn, receivers = found, 1
    return (fn, receivers) if inspect.isfunction(fn) else (None, 0)


def callable_of(namespace: dict, qualname: str) -> Callable:
    """The module-level function, or the method without its receiver."""
    if "." not in qualname:
        return namespace[qualname]
    fn, receivers = find_method(namespace, qualname)
    if fn is None:
        raise KeyError(qualname)
    # bound to a class, not an instance: its --cache digest is stable
    return types.MethodType(fn, NoReceiver) if receivers else fn


# --------------------------------------------------------------------- columns


class _ColumnReader:
    """Which attribute a function reads from the items of one list parameter, if
    that is all it does with the list besides len(), truth and iteration."""

    def __init__(self, uses: dict[str, list], params: list[str]):
        self.uses = uses  # name -> its identifier nodes in the body
        self.params = params
        self.attributes: set[str] = set()
        self.items: list[str] = []  # names bound to an item
        self.bound: set[int] = set()  # start bytes of those bindings

    def read(self, param: str) -> str | None:
        # quadfix false positive: reports O(n^2), but each identifier belongs to one
        # name and is looked at once: linear in the function.
        uses = self.uses.get(param, [])
        if any(is_store(n) for n in uses) or not all(map(self._list_use, uses)):
            return None
        # item names found on the way are appended while this runs
        for name in self.items:
            if name in self.params or not all(map(self._item_name_use, self.uses[name])):
                return None
        return self.attributes.pop() if len(self.attributes) == 1 else None

    def _item_name_use(self, node) -> bool:
        return node.start_byte in self.bound or (not is_store(node) and self._item_use(node))

    def _list_use(self, node) -> bool:
        parent = node.parent
        if parent.type == "not_operator":
            return True
        if parent.type in ("if_statement", "while_statement"):
            return _is_child(parent, "condition", node)
        if parent.type in ("for_statement", "for_in_clause"):
            return _is_child(parent, "right", node) and self._bind(
                parent.child_by_field_name("left")
            )
        if parent.type == "subscript":
            return _is_child(parent, "value", node) and self._subscript_use(parent)
        if parent.type == "argument_list":
            return self._call_use(parent)
        return False

    def _subscript_use(self, node) -> bool:
        indices = node.children_by_field_name("subscript")
        if len(indices) != 1:
            return False
        # rows[i:] is a list of items again, rows[i] an item
        return self._list_use(node) if indices[0].type == "slice" else self._item_use(node)

    def _call_use(self, arguments) -> bool:
        call = arguments.parent
        name = ts_text(call.child_by_field_name("function"))
        if name == "len":
            return True
        loop = call.parent
        if loop.type not in ("for_statement", "for_in_clause"):
            return False
        if not _is_child(loop, "right", call):
            return False
        left = loop.child_by_field_name("left")
        if name == "reversed":
            return self._bind(left)
        # for i, row in enumerate(rows): the second name is the item
        pair = left.named_children if left.type in ("pattern_list", "tuple_pattern") else []
        return name == "enumerate" and len(pair) == 2 and self._bind(pair[1])

    def _bind(self, target) -> bool:
        if target.type != "identifier":
            return False
        name = ts_text(target)
        self.bound.add(target.start_byte)
        if name not in self.items:
            self.items.append(name)
        return True

    def _item_use(self, node) -> bool:
        parent = node.parent
        if parent.type == "assignment":
            return _is_child(parent, "right", node) and self._bind(
                parent.child_by_field_name("left")
            )
        if parent.type != "attribute" or not _is_child(parent, "object", node):
            return False
        name = ts_text(parent.child_by_field_name("attribute"))
        self.attributes.add(name)
        # __price is mangled inside a class; a call or a write is no plain read
        return not name.startswith("__") and _is_plain_read(parent)


def _is_child(parent, field: str, node) -> bool:
    child = parent.child_by_field_name(field)
    return child is not None and (child.start_byte, child.end_byte, child.type) == (
        node.start_byte,
        node.end_byte,
        node.type,
    )


def _is_plain_read(node) -> bool:
    parent = node.parent
    if parent.type == "call" and _is_child(parent, "function", node):
        return False
    if parent.type == "augmented_assignment" and _is_child(parent, "left", node):
        return False
    return parent.type != "delete_statement" and not is_store(node)


def item_columns(fn_node, receivers: int) -> dict[int, str]:
    """Argument position (receiver not counted) -> the one attribute the function
    reads from that list's items, e.g. {0: "price"}."""
    # quadfix false positive: reports O(n^2), but each identifier belongs to one
    # parameter or item name: linear in the function per parameter.
    body = fn_node.child_by_field_name("body")
    nodes = list(ts_walk(body))
    if any(n.type in SCOPES for n in nodes):
        return {}  # a nested scope may reuse a name or keep the list

    uses: dict[str, list] = {}
    for n in nodes:
        if n.type == "identifier" and is_variable(n):
            uses.setdefault(ts_text(n), []).append(n)
    params = param_names(fn_node)
    read = {
        i: _ColumnReader(uses, params).read(p)
        for i, p in enumerate(params[receivers:])
        if p in uses
    }
    return {i: name for i, name in read.items() if name is not None}


class Row:
    """An item with one attribute, as plain as a user's own class."""

    def __init__(self, name: str, value):
        setattr(self, name, value)


def _rows(value, name: str):
    if type(value) not in (list, tuple):
        return value
    return type(value)(Row(name, v) for v in value)


def column_view(fn: Callable, columns: dict[int, str] | None) -> Callable:
    """fn called with the values its columns hold: [5, 1] for items priced 5 and 1."""
    if not columns:
        return fn

    @functools.wraps(fn, assigned=(), updated=())
    def view(*args):
        return fn(*(_rows(a, columns[i]) if i in columns else a for i, a in enumerate(args)))

    view.__signature__ = inspect.signature(fn)  # type: ignore[attr-defined]
    return view


def column_source(name: str, attribute: str) -> str:
    """A function giving the attribute of every row, or None unless each is a plain
    stored value: reading a property or __getattr__ early would run user code, and
    a row without the attribute may lie past the original's answer."""
    return f'''def {name}(rows):
    if rows.__class__ is not list:
        return None
    plain = set()
    values = []
    for row in rows:
        cls = type(row)
        if cls not in plain:
            scopes = [vars(c) for c in cls.__mro__]
            held = [type(s["{attribute}"]) for s in scopes if "{attribute}" in s][:1]
            if (
                cls.__getattribute__ not in (object.__getattribute__, tuple.__getattribute__)
                or any("__getattr__" in s for s in scopes)
                or any(
                    hasattr(t, "__get__")
                    and t.__name__ not in ("member_descriptor", "_tuplegetter")
                    for t in held
                )
            ):
                return None
            plain.add(cls)
        try:
            values.append(row.{attribute})
        except AttributeError:
            return None
    return values
'''
