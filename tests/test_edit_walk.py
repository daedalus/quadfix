"""_rewritten_source (one join, not one copy per edit) and own_walk (no extra list per node)."""

from __future__ import annotations

import pytest

import quadfix.acl as acl
from quadfix.air import DEF_TYPES, own_walk, ts_parse


def edit(start, end, text, rep_src=""):
    return (start, end, text, "q", "spec", "origin", rep_src)


def sequential(src, edits):
    """The edits applied one at a time, last position first, on the shifting buffer."""
    data = src.encode()
    for start, end, text, *_ in sorted(edits, key=lambda e: e[0], reverse=True):
        data = data[:start] + text.encode() + data[end:]
    return data.decode()


# -- _rewritten_source ---------------------------------------------------------
# control first (Rule 19): the reference against itself and against a hand-derived value
def test_reference_matches_a_hand_derived_value():
    src = "aaBBcc"
    edits = [edit(2, 4, "X")]
    assert sequential(src, edits) == "aaXcc"
    assert acl._rewritten_source(src, edits) == "aaXcc"


def test_several_edits_in_any_order():
    src = "0123456789"
    edits = [edit(7, 9, "<>"), edit(0, 1, ""), edit(3, 5, "abc")]
    expected = "12" + "abc" + "56" + "<>" + "9"
    assert acl._rewritten_source(src, edits) == expected
    assert acl._rewritten_source(src, edits[::-1]) == expected


def test_adjacent_edits():
    src = "abcdef"
    assert acl._rewritten_source(src, [edit(0, 3, "X"), edit(3, 6, "Y")]) == "XY"


def test_byte_offsets_after_non_ascii_text():
    src = "é = 1\nx = 2\n"  # é is two bytes: offsets are bytes, not characters
    start = src.encode().index(b"x")
    assert acl._rewritten_source(src, [edit(start, start + 5, "y = 3")]) == "é = 1\ny = 3\n"


def test_insert_at_the_start_of_a_replacement_goes_first():
    src = "def f():\n    pass\n"
    edits = [edit(0, len(src), "def f():\n    return 1\n"), edit(0, 0, "# helper\n")]
    expected = "# helper\ndef f():\n    return 1\n"
    assert acl._rewritten_source(src, edits) == expected
    assert sequential(src, edits) == expected


def test_empty_and_whole_file_edits():
    assert acl._rewritten_source("", [edit(0, 0, "x = 1\n")]) == "x = 1\n"
    assert acl._rewritten_source("abc", []) == "abc"


@pytest.mark.parametrize(
    "edits", [[edit(2, 5, "X"), edit(4, 7, "Y")], [edit(1, 6, "X"), edit(3, 4, "Y")]]
)
def test_overlapping_edits_keep_the_sequential_result(edits):
    src = "0123456789"
    assert acl._rewritten_source(src, edits) == sequential(src, edits)


def test_many_edits_match_the_sequential_result():
    src = "".join(f"line {i}\n" for i in range(300))
    starts = [i * 8 + (i // 10) for i in range(0, 300, 3)]
    edits = [edit(s, s + 4, "L") for s in starts]
    assert acl._rewritten_source(src, edits) == sequential(src, edits)


# -- own_walk ----------------------------------------------------------------------
def key(n):
    return (n.type, n.start_byte, n.end_byte)


def reference(node):
    """Pre-order, left to right; a nested def, class or lambda is neither yielded nor entered."""
    out = [key(node)]
    for child in node.children:
        if child.type not in DEF_TYPES:
            out.extend(reference(child))
    return out


SRC = """
def outer(a, k=lambda y: y):
    x = [i for i in a]
    def inner(b):
        return b + 1
    class C:
        z = 1
    @staticmethod
    def deco(c):
        return c
    f = lambda q: q
    return x, inner, f
"""


def test_own_walk_matches_the_recursive_reference_on_every_node():
    tree = ts_parse(SRC)
    stack, nodes = [tree.root_node], []
    while stack:
        n = stack.pop()
        nodes.append(n)
        stack.extend(n.children)
    assert len(nodes) > 50
    for n in nodes:
        assert [key(x) for x in own_walk(n)] == reference(n)


def test_own_walk_skips_nested_definitions():
    fn = next(n for n in ts_parse(SRC).root_node.children if n.type == "function_definition")
    types = {x.type for x in own_walk(fn)}
    assert "return_statement" in types
    names = [x.text for x in own_walk(fn) if x.type == "identifier"]
    assert b"b" not in names and b"c" not in names and b"z" not in names


def test_own_walk_leaf_and_empty_children():
    leaf = ts_parse("x").root_node.children[0].children[0]
    assert [key(x) for x in own_walk(leaf)] == [key(leaf)]
