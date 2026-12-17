"""Fragment discovery must not depend on the names a function uses.

fragments.py finds inputs by liveness and the output by name, so a rename is
the one structural change that must not move the discovered statement runs.
Both sources are normalized through ast.unparse first: comparing a formatted
source with an unparsed one would compare layouts, not fragments.
"""

from __future__ import annotations

import ast

import pytest

import quadfix.acl as acl
from quadfix.fragments import discover_fragments

NAMES = [n for n, _spec, _decoy, _src in acl.LIBRARY_SOURCES]


def source_of(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def normalized(src):
    return ast.unparse(ast.parse(src))


def rename_all(src):
    """Rename parameters and every assigned name to v<i> (scope-blind but
    consistent everywhere the identifier occurs as a Name)."""
    tree = ast.parse(src)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef))
    names = set()
    for node in ast.walk(fn):
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            names.add(node.id)
        elif isinstance(node, ast.arg):
            names.add(node.arg)
    mapping = {old: f"v{i}" for i, old in enumerate(sorted(names))}

    class Rename(ast.NodeTransformer):
        def visit_Name(self, node):
            node.id = mapping.get(node.id, node.id)
            return node

        def visit_arg(self, node):
            node.arg = mapping.get(node.arg, node.arg)
            return node

        def visit_ExceptHandler(self, node):
            if node.name:
                node.name = mapping.get(node.name, node.name)
            return self.generic_visit(node)

        def visit_Global(self, node):
            node.names = [mapping.get(n, n) for n in node.names]
            return node

        visit_Nonlocal = visit_Global

    tree = Rename().visit(tree)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def spans(src):
    fragments = discover_fragments(src, acl.ts_function(acl.ts_parse(src)))
    return [(f.line, f.end_line) for f in fragments]


def test_some_impl_has_fragments():
    # the invariance test below is vacuous if nothing is ever discovered
    assert any(spans(normalized(source_of(name))) for name in NAMES)


@pytest.mark.parametrize("name", NAMES)
def test_fragment_spans_are_rename_invariant(name):
    src = normalized(source_of(name))
    assert spans(src) == spans(normalized(rename_all(src)))
