"""Partial-tree matching: statement runs inside a function, as callable wrappers."""

from __future__ import annotations

import itertools
from bisect import bisect_left
from dataclasses import dataclass

from .air import (
    COMPREHENSIONS,
    DEF_TYPES,
    POP_METHODS,
    PUSH_METHODS,
    _loop_transfers,
    _store_under,
    _variable_under,
    function_locals,
    is_store,
    is_variable,
    line_of,
    own_walk,
    ts_text,
)

WRAPPER_NAME = "__quadfix_fragment"
MAX_RUN = 12  # longest statement run tried per block
MIN_SORTED = 2  # fewer names than this have no order to sort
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


def _id_pairs(node):
    """(identifier, its parent) for every identifier in node's own statements,
    in document order; the parent comes from the walk itself: Node.parent costs
    O(depth) in py-tree-sitter, so looking it up per node makes deep expressions
    quadratic."""
    # quadfix false positive: reports O(n^2) for the while loop times the child
    # generator, but it is a worklist: each node is pushed exactly once (when its
    # parent is popped) and popped exactly once, and the generator yields one
    # node's own children, so the pushes total the node count: linear.
    stack = [(node, node.parent)]
    while stack:
        n, parent = stack.pop()
        if n.type == "identifier":
            yield n, parent
        elif n.type not in DEF_TYPES:
            kids = n.children
            if kids:
                stack.extend((c, n) for c in reversed(kids))


def _loads(node) -> set[str]:
    return {
        ts_text(c)
        for c, parent in _id_pairs(node)
        if _variable_under(c, parent) and not _store_under(c, parent)
    }


def _stores(node) -> set[str]:
    return {
        ts_text(c)
        for c, parent in _id_pairs(node)
        if _variable_under(c, parent) and _store_under(c, parent)
    }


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
    # quadfix false positive: reports O(n^2) for the nested loops, but each own_walk covers a
    # different statement's subtree, so every node is visited once: linear in the run's size.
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
    # quadfix false positive: reports O(n^3), but the inner loop is capped by MAX_RUN,
    # so this is O(len(stmts) * MAX_RUN), linear in the block.
    for i in range(len(stmts)):
        seen_loop = False
        for j in range(i + 1, min(len(stmts), i + MAX_RUN) + 1):
            seen_loop = seen_loop or has_loop[j - 1]
            if seen_loop:
                yield stmts[i:j]


class _Liveness:
    """Names read after a run, or anywhere in a loop that encloses it.

    The function and each enclosing loop are walked once; each run then costs
    O(names asked), not a walk of the function (quadratic in the number of runs).
    Both indexes are built on first use: most functions ask once or never.
    """

    def __init__(self, fn):
        self.fn = fn
        self.last: dict[str, int] | None = None  # name -> offset of its last mention
        self.loop_reads: dict[int, dict[str, list[int]]] = {}  # loop id -> name -> load offsets

    def _index_last(self) -> None:
        self.last = {}
        for n in own_walk(self.fn):  # document order: the last write wins
            if is_variable(n):
                self.last[ts_text(n)] = n.start_byte

    def _reads_in(self, loop) -> dict[str, list[int]]:
        if loop.id in self.loop_reads:
            return self.loop_reads[loop.id]
        reads: dict[str, list[int]] = {}
        for n in own_walk(loop):  # document order: offsets stay sorted
            if is_variable(n) and not is_store(n):
                reads.setdefault(ts_text(n), []).append(n.start_byte)
        self.loop_reads[loop.id] = reads
        return reads

    def after(self, run, names: set[str]) -> set[str]:
        # quadfix false positive: reports O(n^2) for the ancestor walk times the comprehension, but
        # the walk is bounded by the nesting depth (CPython allows at most 100 indentation levels)
        # and the comprehension by the names asked, so the cost does not grow quadratically with the
        # function's size.
        if self.last is None:
            self._index_last()
        start, end = run[0].start_byte, run[-1].end_byte
        # mentioned after the run: its last mention lies past the run's end
        live = {name for name in names if self.last.get(name, -1) >= end}
        node = run[0].parent
        while node is not None and node.id != self.fn.id:
            if node.type in ("for_statement", "while_statement"):
                reads = self._reads_in(node)
                # the next iteration reads what the run leaves, from outside the run
                live |= {name for name in names if _read_outside(reads.get(name, ()), start, end)}
            node = node.parent
        return live


def _read_outside(reads: list[int], start: int, end: int) -> bool:
    """A load in the loop (`reads`: its sorted offsets) that is not inside [start, end)."""
    return len(reads) > bisect_left(reads, end) - bisect_left(reads, start)


def _inputs(run, local: set[str]) -> list[str]:
    """Locals read before the run itself binds them, in order of first use.
    A name bound inside a statement (`for x in xs`) is local to it."""
    # quadfix false positive: reports O(n*local) and a hidden sorted(), but the set
    # intersection iterates the smaller side (one statement's names) and the sorted
    # orders those names only: linear in the names mentioned.
    bound: set[str] = set()
    inputs: list[str] = []
    in_inputs: set[str] = set()
    for stmt in run:
        stores = _stores(stmt)
        for name in _by_first_use(stmt, _loads(stmt) & local - bound - stores):
            if name not in in_inputs:
                in_inputs.add(name)
                inputs.append(name)
        bound |= stores
    return inputs


def _by_first_use(stmt, names: set[str]) -> list[str]:
    """`names` in the order the statement first mentions them: one walk, stopped
    as soon as every name has been seen; the parents come from the walk itself
    (Node.parent costs O(depth) in py-tree-sitter)."""
    if len(names) < MIN_SORTED:
        return list(names)
    first: dict[str, int] = {}
    for c, parent in _id_pairs(stmt):
        name = ts_text(c)
        if not _variable_under(c, parent) or name not in names or name in first:
            continue
        first[name] = c.start_byte
        if len(first) == len(names):
            break
    return sorted(names, key=first.__getitem__)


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
    # quadfix false positive: reports O(n^2) for the run loop inside the block loop, but the blocks
    # are disjoint, each statement lies in at most MAX_RUN^2 runs, and set(inputs) runs only once
    # inputs holds at most MAX_INPUTS names: linear in the function, beyond the cost of _inputs.
    data = src.encode()
    local = set(function_locals(fn_node))
    body = fn_node.child_by_field_name("body")
    found: list[Fragment] = []
    liveness = _Liveness(fn_node)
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
        mutated = set().union(*(_mutated(s) for s in run))
        if not inputs or len(inputs) > MAX_INPUTS or mutated & set(inputs):
            continue
        written = set().union(*(_stores(s) for s in run))
        outputs = liveness.after(run, written)
        if len(outputs) != 1:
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
