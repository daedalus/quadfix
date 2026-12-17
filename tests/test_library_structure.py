"""Structural invariants of the library sources.

The tool analyzes with tree-sitter while the tests build with `ast`: the two
parsers must see the same function. The mechanism matrix and the guards are
registries that drift silently when a spec is renamed or removed.
"""

from __future__ import annotations

import ast

import pytest

import quadfix.acl as acl

NAMES = [n for n, _spec, _decoy, _src in acl.LIBRARY_SOURCES]
GUARD_TOKENS = ("type", "__class__", "isinstance", "except TypeError")


def source_of(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def function_of(src):
    return next(n for n in ast.parse(src).body if isinstance(n, ast.FunctionDef))


@pytest.mark.parametrize("name", NAMES)
def test_ast_and_tree_sitter_agree_on_the_function(name):
    src = source_of(name)
    fn = function_of(src)
    ts_fn = acl.ts_function(acl.ts_parse(src))
    assert acl.ts_text(ts_fn.child_by_field_name("name")) == fn.name
    py_args = [a.arg for a in fn.args.posonlyargs + fn.args.args]
    assert acl.param_names(ts_fn) == py_args


@pytest.mark.parametrize("name", NAMES)
def test_unparse_reparse_keeps_the_tree(name):
    # unparse drops what the AST keeps only in attributes (type comments...):
    # a library source that relied on one would change here
    tree = ast.parse(source_of(name))
    again = ast.parse(ast.unparse(tree))
    assert ast.dump(tree, include_attributes=False) == ast.dump(again, include_attributes=False)


def test_mechanism_matrix_names_exist():
    assert acl.SPEC_MECHANISM
    for spec_name, mechanism in acl.SPEC_MECHANISM.items():
        assert spec_name in acl.SPECS, spec_name
        assert mechanism in acl.MECHANISMS, spec_name
        assert acl.mechanism_of(spec_name) == mechanism


def test_guarded_specs_have_a_guarded_impl():
    guarded = [name for name, spec in acl.SPECS.items() if spec.guarded]
    assert guarded
    for spec_name in guarded:
        sources = [s for _n, sn, d, s in acl.LIBRARY_SOURCES if sn == spec_name and not d]
        assert any(t in s for s in sources for t in GUARD_TOKENS), spec_name
