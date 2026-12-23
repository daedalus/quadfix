"""The impl cube shared by rref.py and tensor.py: one matrix per [[impl]].

  transition  parent node type x child node type counts
  depth       node type x enclosing-loop depth counts (0..3, 4 = deeper)

Callers put <repo>/src on sys.path before importing this module.
"""

import json
import tomllib
from pathlib import Path

import numpy as np

from quadfix.air import ts_function, ts_parse, ts_walk

MAX_DEPTH = 4
SLOW = {"quadratic", "cubic+", "exponential"}
FAST = {"linear", "constant"}
LOOP_TYPES = {
    "for_statement",
    "while_statement",
    "list_comprehension",
    "set_comprehension",
    "dictionary_comprehension",
    "generator_expression",
}


class Cube:
    """Labelled impls from features.json, parsed once, and their encodings."""

    def __init__(self, features, repo):
        with open(Path(repo) / "src" / "quadfix" / "library.toml", "rb") as fh:
            src = {e["name"]: e["src"] for e in tomllib.load(fh)["impl"]}
        rows = [r for r in json.loads(Path(features).read_text())["rows"] if "cls" in r]
        self.names = [r["name"] for r in rows if r["name"] in src]
        self.by_name = {r["name"]: r for r in rows}
        # quadfix false positive: reports O(n^2) for the nested comprehensions, but types walks
        # each impl's tree once: one pass over all nodes.
        self.fns = {n: ts_function(ts_parse(src[n])) for n in self.names}
        self.types = sorted({x.type for f in self.fns.values() for x in ts_walk(f) if x.is_named})
        self.type_index = {t: i for i, t in enumerate(self.types)}

    def transition(self, fn):
        """e.g. `for_statement -> block` adds 1 at [for_statement, block]."""
        m = np.zeros((len(self.types), len(self.types)))
        for x in ts_walk(fn):
            if not x.is_named:
                continue
            for c in x.named_children:
                m[self.type_index[x.type], self.type_index[c.type]] += 1
        return m

    def depth(self, fn):
        """e.g. a `subscript` inside two loops adds 1 at [subscript, 2]."""
        # quadfix false positive: reports O(n^2) for the child extend inside the stack loop, but
        # each node is pushed once: one pass over the tree.
        m = np.zeros((len(self.types), MAX_DEPTH + 1))
        stack = [(fn, 0)]
        while stack:
            x, d = stack.pop()
            if x.is_named:
                m[self.type_index[x.type], min(d, MAX_DEPTH)] += 1
            inner = d + (x.type in LOOP_TYPES)
            stack.extend((c, inner) for c in x.children)
        return m

    def stack(self, encode):
        """The cube: encode(fn) for every impl, impls on axis 0."""
        return np.stack([encode(self.fns[n]) for n in self.names])

    def column(self, key):
        """A features.json field per impl, e.g. column("n_nodes")."""
        return np.array([self.by_name[n][key] for n in self.names])

    def labels(self):
        """(labelled mask over impls, slow mask over the labelled ones); decoys unlabelled."""
        cls = self.column("cls")
        labelled = np.isin(cls, list(SLOW | FAST)) & ~self.column("decoy").astype(bool)
        return labelled, np.isin(cls, list(SLOW))[labelled]


def unit_log(cube):
    """log1p, then each impl's matrix scaled to unit norm: size removed."""
    cube = np.log1p(cube)
    return cube / np.linalg.norm(cube.reshape(len(cube), -1), axis=1)[:, None, None]


def loo_centroid(z, y):
    """Leave-one-out nearest-centroid accuracy of boolean labels y."""
    ok = 0
    for i in range(len(y)):
        keep = np.arange(len(y)) != i
        to_true = np.linalg.norm(z[i] - z[keep & y].mean(0))
        to_false = np.linalg.norm(z[i] - z[keep & ~y].mean(0))
        ok += (to_true < to_false) == y[i]
    return ok / len(y)
