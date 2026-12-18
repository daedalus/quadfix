"""Mechanical rewrites: source edits for patterns whose fix needs no problem
identification. `counting_while` -> the for-range form quadfix already hints,
and a list used as a queue (`.pop(0)` / `.insert(0, ...)`) -> collections.deque.
Both are behaviour-preserving by construction; analysis.py still verifies the
rewritten function against the original on the input model before applying.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .air import counting_while, is_field, is_store, own_walk, positional_args, ts_text


@dataclass
class MechanicalEdit:
    start: int  # byte range to replace
    end: int
    text: str
    line: int
    pattern: str  # reporting key: which mechanical family
    note: str  # human-readable, for the report row
    rep_src: str  # import marker consumed by _rewritten_source


# a statement that cannot be cut out cleanly becomes this no-op instead
NO_OP = "pass"


def _drop_statement(node, line: int, note: str) -> MechanicalEdit:
    """Remove a statement: its whole line when it is alone there, else `pass`
    in its place (`x = 1; i = 0` -> `x = 1; pass`), so no blank line is left
    and a body never empties."""
    prev, nxt = node.prev_named_sibling, node.next_named_sibling
    alone = (prev is None or prev.end_point[0] < node.start_point[0]) and (
        nxt is None or nxt.start_point[0] > node.end_point[0]
    )
    if alone and (prev is not None or nxt is not None):  # a statement stays in the block
        start = node.start_byte - node.start_point[1]  # the line's indentation
        return MechanicalEdit(start, node.end_byte + 1, "", line, "counting_while", note, "")
    return MechanicalEdit(node.start_byte, node.end_byte, NO_OP, line, "counting_while", note, "")


def _init_statement(start):
    """The `i = a` expression statement around the init value `a`."""
    return start.parent.parent


def _counting_edits(fn_node) -> list[MechanicalEdit]:
    """`i = a; while i < n: ...; i += 1` -> `for i in range(a, n)`: the
    header swap the hint prints, plus dropping the increment and the now dead
    init (the range evaluates `a`, once, as the init did). Only a literal
    positive step is mechanical: a variable step is only equivalent when
    positive, which is a fact about values, not syntax."""
    # quadfix false positive: reports O(n^2) for the walk x counting_while, but each
    # counting_while scans only its own while's subtree (the same call the AIR extractor
    # makes per while), so over the walk each node is reached a bounded number of times.
    edits = []
    for node in own_walk(fn_node):
        if node.type != "while_statement":
            continue
        counting = counting_while(node)
        if counting is None or not counting.step.isdigit():
            continue
        body = node.child_by_field_name("body")
        stmts = [c for c in body.named_children if c.type != "comment"]
        inc = stmts[-1]
        init = _init_statement(counting.start)
        colon = next(c for c in node.children if c.type == ":")
        # one note for the whole group: the report row shows the first edit's
        note = (
            f"counting `while` over `{counting.var}` -> "
            f"`for {counting.var} in {counting.range_text()}`"
        )
        edits.append(_drop_statement(init, init.start_point[0] + 1, note))
        # only the header up to its colon: the colon, any comment and the body's
        # own indentation (tabs too) stay as written
        edits.append(
            MechanicalEdit(
                node.start_byte,
                colon.start_byte,
                f"for {counting.var} in {counting.range_text()}",
                node.start_point[0] + 1,
                "counting_while",
                note,
                "",
            )
        )
        edits.append(_drop_statement(inc, inc.start_point[0] + 1, note))
    return edits


# methods that keep their meaning on a deque; pop()/append() at the back are
# identical, extend too. pop(0) and insert(0, ...) are the front-ops to rewrite.
QUEUE_KEEP_METHODS = {"append", "appendleft", "popleft", "extend", "pop"}


def _front_method(name: str) -> str | None:
    """The deque method that replaces `name(0, ...)`, or None."""
    return {"pop": "popleft", "insert": "appendleft"}.get(name)


def _queue_call_ok(node) -> bool:
    """Is this `q.method(...)` call queue-safe (or itself the front-op)?"""
    func = node.child_by_field_name("function")
    if func is None:
        return False
    name = ts_text(func.child_by_field_name("attribute"))
    if name in QUEUE_KEEP_METHODS and name != "pop":
        return True
    args = positional_args(node)
    if name == "pop" and not args:  # back-pop: identical on a deque
        return True
    return (
        _front_method(name) is not None
        and args
        and args[0].type == "integer"
        and ts_text(args[0]) == "0"
        and (name == "pop" or len(args) == 2)
    )


def _queue_use_ok(node) -> bool:
    """Is this identifier use of the container safe on a deque? Boolean
    contexts, len(), for-in iteration and the queue methods are; a subscript,
    a comparison or a call argument is not."""
    parent = node.parent
    if parent is None:
        return False
    if parent.type == "attribute" and is_field(node, "object"):
        if parent.parent is None or parent.parent.type != "call":
            return False
        return _queue_call_ok(parent.parent)
    if parent.type == "argument_list":
        call = parent.parent
        return (
            call is not None
            and call.type == "call"
            and ts_text(call.child_by_field_name("function")) == "len"
        )
    if parent.type == "for_statement":
        return is_field(node, "right")
    if parent.type in ("if_statement", "while_statement", "elif_clause"):
        return is_field(node, "condition")
    if parent.type in ("unary_operator", "boolean_operator", "parenthesized_expression"):
        return _queue_use_ok(parent)
    return False


def _empty_list_init(node) -> bool:
    """`[]` or `list()`: a container we could re-type to deque()."""
    return (
        node.type == "list"
        and not node.named_children
        or (
            node.type == "call"
            and ts_text(node.child_by_field_name("function")) == "list"
            and not positional_args(node)
        )
    )


def _record_assignment(node, inits: dict[str, Any], bad: set[str]) -> None:
    """`name = value`: an empty-list value is a queue init (a second one makes
    the name unusable); anything else bound to the name rules it out."""
    target = node.child_by_field_name("left")
    value = node.child_by_field_name("right")
    if target is None or target.type != "identifier":
        return
    name = ts_text(target)
    if value is not None and _empty_list_init(value):
        if name in inits:
            bad.add(name)  # two inits: no single switch site
        inits[name] = value
        return
    bad.add(name)  # bound to something else: not ours to re-type


def _queue_candidates(fn_node) -> tuple[dict[str, Any], set[str]]:
    """(empty-list inits, names unusable as queues): a container qualifies only
    when it has exactly one `[]`/`list()` init and every use is queue-safe."""
    inits: dict[str, Any] = {}
    bad: set[str] = set()
    for node in own_walk(fn_node):
        if node.type == "assignment":
            _record_assignment(node, inits, bad)
        elif node.type == "identifier" and not is_field(node, "left") and not _queue_use_ok(node):
            bad.add(ts_text(node))
        elif (
            node.type == "identifier"
            and is_store(node)
            and ts_text(node) in inits
            and node.parent is not None
            and node.parent.type not in ("assignment", "expression_statement")
        ):
            # `for q in a:` rebinds q (a plain assignment is the init, handled
            # above): it is no longer the queue
            bad.add(ts_text(node))
    return inits, bad


def _front_call_edit(node, name: str, method: str) -> MechanicalEdit:
    args = positional_args(node)
    value = ts_text(args[1]) if len(args) == 2 else None
    return MechanicalEdit(
        node.start_byte,
        node.end_byte,
        f"{name}.{method}({value or ''})",
        node.start_point[0] + 1,
        "queue_list",
        f"`{ts_text(node)}` -> `{name}.{method}(...)` on a deque",
        "from collections import deque\nq = deque()",
    )


def _queue_edits(fn_node) -> list[MechanicalEdit]:
    """A list used as a queue (`.pop(0)`, `.insert(0, x)`) -> deque: switch the
    one empty-list init, rewrite the front-ops. Fires only when every use of
    the container is queue-safe; anything else (subscripts, membership,
    passing it elsewhere) keeps the list."""
    inits, bad = _queue_candidates(fn_node)
    edits = []
    for node in own_walk(fn_node):
        if node.type != "call":
            continue
        func = node.child_by_field_name("function")
        if func is None or func.type != "attribute":
            continue
        obj = func.child_by_field_name("object")
        if obj is None or obj.type != "identifier":
            continue
        name = ts_text(obj)
        method = _front_method(ts_text(func.child_by_field_name("attribute")))
        # `s.pop()` is a back-pop, the same on a deque: only `pop(0)` moves
        args = positional_args(node)
        front = bool(args) and args[0].type == "integer" and ts_text(args[0]) == "0"
        if method is not None and front and name not in bad and name in inits:
            edits.append(_front_call_edit(node, name, method))
    switched: set[str] = set()
    for edit in edits[:]:  # one init switch per container, not per call site
        name = edit.text.split(".")[0]
        if name in switched:
            continue
        switched.add(name)
        init = inits[name]
        edits.append(
            MechanicalEdit(
                init.start_byte,
                init.end_byte,
                "deque()",
                init.start_point[0] + 1,
                "queue_list",
                f"`{name} = []` -> `{name} = deque()`",
                "from collections import deque\nq = deque()",
            )
        )
    return edits


def mechanical_edits(fn_node) -> list[MechanicalEdit]:
    """All mechanical pattern edits for one function, in source order."""
    return sorted(_counting_edits(fn_node) + _queue_edits(fn_node), key=lambda e: e.start)
