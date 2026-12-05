"""Partial-tree matching: statement runs inside a function, as callable wrappers."""

from __future__ import annotations

import itertools
from dataclasses import dataclass

from .air import (
    COMPREHENSIONS,
    PATTERN_TYPES,
    POP_METHODS,
    PUSH_METHODS,
    _loop_transfers,
    function_locals,
    is_field,
    is_variable,
    line_of,
    own_walk,
    ts_text,
)

WRAPPER_NAME = "__quadfix_fragment"
MAX_RUN = 12  # longest statement run tried per block
MAX_FRAGMENTS = 200  # candidate runs per function
MAX_INPUTS = 2  # specs take at most two arguments
LOOPS = {"for_statement", "while_statement"} | COMPREHENSIONS
BLOCKS = {"block", "module"}
# A run that returns, yields or rebinds scope cannot become one expression
UNSAFE = {
    "return_statement",
    "yield",
    "await",
    "global_statement",
    "nonlocal_statement",
    "delete_statement",
}
MUTATORS = PUSH_METHODS | POP_METHODS | {"extend", "insert", "sort", "reverse", "clear", "update"}
BINDERS = {"assignment": "left", "for_statement": "left", "for_in_clause": "left"}


@dataclass
class Fragment:
    """A run of consecutive statements, as `def wrapper(inputs): ...; return output`."""

    start: int
    end: int
    line: int
    end_line: int
    inputs: list[str]
    output: str
    body: str

    def wrapper(self, params: tuple[str, ...]) -> str:
        return f"def {WRAPPER_NAME}({', '.join(params)}):\n{self.body}    return {self.output}\n"


def _is_store(node) -> bool:
    """`x` in `x = ...`, `for x in`, `(a, b) = ...`: a plain binding, not a read."""
    top = node
    while top.parent is not None and top.parent.type in PATTERN_TYPES:
        top = top.parent
    parent = top.parent
    if parent is None:
        return False
    field = BINDERS.get(parent.type)
    if parent.type == "named_expression":
        field = "name"
    return field is not None and is_field(top, field)


def _loads(node) -> set[str]:
    return {ts_text(n) for n in own_walk(node) if is_variable(n) and not _is_store(n)}


def _stores(node) -> set[str]:
    return {ts_text(n) for n in own_walk(node) if is_variable(n) and _is_store(n)}


def _mutated(node) -> set[str]:
    """Names changed in place: `a[i] = v`, `a[i] += v`, `a.append(v)`."""
    found = set()
    for n in own_walk(node):
        target = None
        if n.type in ("assignment", "augmented_assignment"):
            left = n.child_by_field_name("left")
            if left is not None and left.type == "subscript":
                target = left.child_by_field_name("value")
        elif n.type == "call":
            func = n.child_by_field_name("function")
            attr = func.child_by_field_name("attribute") if func.type == "attribute" else None
            if attr is not None and ts_text(attr) in MUTATORS:
                target = func.child_by_field_name("object")
        if target is not None and target.type == "identifier":
            found.add(ts_text(target))
    return found


def _is_safe(run) -> bool:
    for stmt in run:
        if _loop_transfers(stmt):
            return False
        for n in own_walk(stmt):
            multiline_string = n.type == "string" and n.start_point[0] != n.end_point[0]
            if n.type in UNSAFE or multiline_string:
                return False
    return True


def _runs(block):
    """Every run of consecutive statements in a block that holds a loop."""
    stmts = [c for c in block.named_children if c.type != "comment"]
    # Walk each statement once; a run holds a loop iff one of its statements does.
    has_loop = [any(n.type in LOOPS for n in own_walk(s)) for s in stmts]
    for i in range(len(stmts)):
        seen_loop = False
        for j in range(i + 1, min(len(stmts), i + MAX_RUN) + 1):
            seen_loop = seen_loop or has_loop[j - 1]
            if seen_loop:
                yield stmts[i:j]


def _live_after(fn, run) -> set[str]:
    """Names read after the run, or anywhere in a loop that encloses it."""
    start, end = run[0].start_byte, run[-1].end_byte
    live = {ts_text(n) for n in own_walk(fn) if is_variable(n) and n.start_byte >= end}
    node = run[0].parent
    while node is not None and node.id != fn.id:
        if node.type in ("for_statement", "while_statement"):
            # the next iteration reads what the run leaves, from outside the run
            live |= {
                ts_text(n)
                for n in own_walk(node)
                if is_variable(n) and not _is_store(n) and not start <= n.start_byte < end
            }
        node = node.parent
    return live


def _inputs(run, local: set[str]) -> list[str]:
    """Locals read before the run itself binds them, in order of first use.
    A name bound inside a statement (`for x in xs`) is local to it."""
    bound: set[str] = set()
    inputs: list[str] = []
    in_inputs: set[str] = set()
    for stmt in run:
        stores = _stores(stmt)
        for name in sorted(
            _loads(stmt) & local - bound - stores, key=lambda s: _first_use(stmt, s)
        ):
            if name not in in_inputs:
                in_inputs.add(name)
                inputs.append(name)
        bound |= stores
    return inputs


def _first_use(stmt, name: str) -> int:
    return next(n.start_byte for n in own_walk(stmt) if is_variable(n) and ts_text(n) == name)


def _body(data: bytes, run) -> str:
    """The run's text re-indented to one wrapper level."""
    col = run[0].start_point[1]
    text = data[run[0].start_byte : run[-1].end_byte].decode()
    lines = text.split("\n")
    lines = [lines[0]] + [ln[col:] if ln.strip() else "" for ln in lines[1:]]
    return "".join(f"    {ln}\n" if ln else "\n" for ln in lines)


def discover_fragments(src: str, fn_node) -> list[Fragment]:
    """Statement runs inside fn_node (not the whole body) that read inputs and
    leave exactly one live result, ready to be matched against the specs."""
    data = src.encode()
    local = set(function_locals(fn_node))
    body = fn_node.child_by_field_name("body")
    found: list[Fragment] = []
    blocks = [n for n in own_walk(body) if n.type in BLOCKS]
    for run in itertools.chain.from_iterable(_runs(b) for b in blocks):
        if len(found) >= MAX_FRAGMENTS:
            break
        whole = run[0].start_byte == body.named_children[0].start_byte and run[-1].end_byte == (
            body.named_children[-1].end_byte
        )
        if whole or not _is_safe(run):
            continue
        inputs = _inputs(run, local)
        written = set().union(*(_stores(s) for s in run))
        outputs = written & _live_after(fn_node, run)
        mutated = set().union(*(_mutated(s) for s in run))
        if not inputs or len(inputs) > MAX_INPUTS or len(outputs) != 1 or mutated & set(inputs):
            continue
        found.append(
            Fragment(
                run[0].start_byte,
                run[-1].end_byte,
                line_of(run[0]),
                run[-1].end_point[0] + 1,
                inputs,
                outputs.pop(),
                _body(data, run),
            )
        )
    return found


__all__ = ["Fragment", "WRAPPER_NAME", "discover_fragments"]
