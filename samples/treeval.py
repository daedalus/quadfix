"""The tree-evaluation problem as a user program: a full binary tree in heap
order, the recursion re-checking both children before using them."""
from __future__ import annotations


def root(leaves, tables):
    """The root's value, each child computed twice per node."""
    internal = len(tables)

    def value(i):
        if i >= internal:
            return leaves[i - internal]
        if value(2 * i + 1) is None or value(2 * i + 2) is None:
            return None
        return tables[i][value(2 * i + 1)][value(2 * i + 2)]

    return value(0)
