"""Mechanical rewrites must reach a fixed point.

The counting-`while` and list-as-queue edits are applied to the source and the
result is analyzed again: a rule that produced a new match would oscillate
(rewrite, re-rewrite) instead of converging.
"""

from __future__ import annotations

import pytest

import quadfix.acl as acl

NAMES = [n for n, _spec, _decoy, _src in acl.LIBRARY_SOURCES]


def source_of(name):
    return next(s for n, _spec, _decoy, s in acl.LIBRARY_SOURCES if n == name)


def edits_of(src):
    return acl.mechanical_edits(acl.ts_function(acl.ts_parse(src)))


def apply_edits(src, edits):
    data = src.encode()
    for edit in sorted(edits, key=lambda e: e.start, reverse=True):
        data = data[: edit.start] + edit.text.encode() + data[edit.end :]
    return data.decode()


def test_some_impl_fires_a_mechanical_edit():
    # the fixed-point test below is vacuous unless an edit exists somewhere
    assert any(edits_of(source_of(name)) for name in NAMES)


@pytest.mark.parametrize("name", NAMES)
def test_mechanical_edits_reach_a_fixed_point(name):
    once = apply_edits(source_of(name), edits_of(source_of(name)))
    assert edits_of(once) == []
