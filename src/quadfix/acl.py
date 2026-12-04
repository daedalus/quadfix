#!/usr/bin/env python3
"""
ACL - Algorithmic Convergence Laboratory (consolidated, single module)

One self-contained module that runs the whole pipeline. All program structure is
read with tree-sitter (the Python grammar); Python's compiler is used only to run
programs. Requires:  pip install tree-sitter tree-sitter-python

  1. SAIR   - semantic specifications: each problem is defined by an oracle written
              straight from its mathematical definition, never by a "brute" impl.
  2. Library- reference implementations as *source strings* (quadratic, n log n,
              linear, plus deliberate decoys), verified against the oracles.
  3. AIR    - operational structure from the tree-sitter parse tree: loop nests, extents, containers,
              and a sound-ish amortization rule ("popped every iteration, pushed
              only outside the loop" => the loop costs at most the total pushes).
  4. Cost   - growth measured by counting executed source lines (sys.settrace) on
              adversarial input shapes; log-log slope ~1 => linear, ~2 => quadratic.
  5. CEGIS  - counterexample-guided synthesis over two program sketches with holes.
              Every counterexample the verifier finds is kept, and later candidates
              are rejected against that set *before* the expensive verifier runs.
  6. Convergence - mutate every program (alpha-renaming, comparison flips) with
              byte-range rewrites over the tree-sitter tree, and count distinct
              programs at three levels: raw tree, normalized tree, behaviour.
              Behaviour groups are then re-checked against the specs, so programs
              that merely collide on the probe set are split by a counterexample.
  7. Report - for every quadratic implementation: a verified faster replacement
              (library or synthesized), with measured growth and the static bound.

What this does NOT prove (also printed at the end): bounded-exhaustive + random
testing is evidence, not a proof of equivalence; the specs and the two sketches are
hand-written; synthesis fills holes, it does not invent skeletons.

Standalone tool - analyze ANY Python program:
    python -m quadfix analyze prog.py           # static: every function, method,
                                             # nested function and top-level loop
    python -m quadfix prog.py                   # same (shorthand)
    cat prog.py | python -m quadfix -           # from stdin
    python -m quadfix prog.py --run             # + import it, identify known problems
                                             #   by behaviour, measure growth
    python -m quadfix prog.py --rewrite fast.py # + write a copy with identified
                                             #   functions replaced and re-verified
    python -m quadfix prog.py --run -f two_sum --input-gen \
        'lambda n, rng: [(list(range(n)), -1)]'   # custom input model
    python -m quadfix prog.py --json            # machine-readable report
    python -m quadfix prog.py --rewrite fast.py --prove [N]
                                             # + Z3 proof that each rewritten
                                             #   function equals the original for
                                             #   EVERY integer list of length <= N
    python -m quadfix prove prog.py f g -n 6    # prove any two functions equivalent

  Static analysis (tree-sitter, works on files with syntax errors): loop nest
  and extents (comprehensions included), amortized stack/deque/heap loops,
  hidden linear work inside loops (`x in some_list`, list.pop(0), insert,
  index/count/remove, sum/max/min/sorted over a sequence, slices), pairwise
  i<j scans, backward nearest-smaller scans, and a fix for each.
  --run imports the file under __name__ != "__main__" (its top-level code does
  run - use it on code you trust) and executes module-level functions under a
  line budget. When the static bound exceeds the line counts (work done in C
  builtins), it also times the function at larger sizes.
  --prove (optional, pip install z3-solver) runs the unmodified functions on
  Z3-backed integers and explores every branch: a bounded proof over all
  integer values, or the shortest counterexample. Rewrites that fail it are
  withheld. Code needing concrete values (hashing, value indexing, //, %) is
  reported as not provable, never as proved.

Laboratory experiment:
    python -m quadfix demo                 # full run (~3 s); also `python -m quadfix`
    python -m quadfix demo --quick         # smaller cost sizes and fewer mutants
    python -m quadfix demo --show-source   # also print synthesized programs in full
    python -m quadfix demo --mutants 25 --seed 7

Exit status: demo - 0 only if every self-check passes; analyze - 0 unless a
rewrite fails re-verification (1) or the file cannot be read (2); prove - 0
proved, 1 counterexample, 2 usage error, 3 inconclusive.
"""

from __future__ import annotations

import argparse
import hashlib
import heapq
import inspect
import itertools
import math
import random
import re
import sys
import time
from collections import Counter, defaultdict, deque
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field

try:
    import tree_sitter_python
    from tree_sitter import Language, Parser
except ImportError:  # pragma: no cover
    sys.exit("ACL needs tree-sitter: pip install tree-sitter tree-sitter-python")

PY_LANGUAGE = Language(tree_sitter_python.language())

# ============================================================================
# Small utilities
# ============================================================================

FAILURES: list[str] = []


def check(cond: bool, message: str) -> None:
    """Record a self-check. The run continues; the exit status reports failures."""
    if not cond:
        FAILURES.append(message)
        print(f"  !! SELF-CHECK FAILED: {message}")


def section(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def table(headers: list[str], rows: list[list]) -> None:
    rows = [[str(c) for c in r] for r in rows]
    widths = [
        max(len(h), *(len(r[i]) for r in rows)) if rows else len(h) for i, h in enumerate(headers)
    ]
    print("  " + "  ".join(h.ljust(w) for h, w in zip(headers, widths)))
    print("  " + "  ".join("-" * w for w in widths))
    for r in rows:
        print("  " + "  ".join(c.ljust(w) for c, w in zip(r, widths)))


def short_hash(text: str, n: int = 12) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:n]


def copy_args(args: tuple) -> tuple:
    """Implementations may mutate their inputs; give each call fresh lists."""
    return tuple(list(x) if isinstance(x, list) else x for x in args)


def run_safe(fn: Callable, args: tuple):
    """Observable behaviour = return value, or the type of the exception raised."""
    try:
        return ("ok", fn(*copy_args(args)))
    except Exception as exc:  # noqa: BLE001 - exceptions are behaviour here
        return ("raise", type(exc).__name__)


def arity(fn: Callable) -> int:
    return len(inspect.signature(fn).parameters)


def load(src: str, tag: str) -> Callable:
    """Compile a source string holding exactly one function and return it."""
    filename = f"<acl:{tag}>"
    namespace = {"deque": deque, "heapq": heapq}
    exec(compile(src, filename, "exec"), namespace)  # noqa: S102 - our own sources
    fns = [
        v
        for v in namespace.values()
        if inspect.isfunction(v) and v.__code__.co_filename == filename
    ]
    if len(fns) != 1:
        raise ValueError(f"{tag}: expected exactly one function, found {len(fns)}")
    return fns[0]


def lists(alphabet: tuple, lo: int, hi: int) -> Iterable[list]:
    for n in range(lo, hi + 1):
        for t in itertools.product(alphabet, repeat=n):
            yield list(t)


# ============================================================================
# 1. SAIR - semantic specifications
# ============================================================================


@dataclass
class Counterexample:
    args: tuple
    expected: object
    actual: object

    def __str__(self) -> str:
        shown = ", ".join(repr(a) for a in self.args)
        return f"f({shown}) expected {self.expected!r}, got {self.actual[1]!r}" + (
            "" if self.actual[0] == "ok" else " (raised)"
        )


@dataclass(frozen=True)
class ProofDomain:
    """Input space for --prove: integer lists, optionally a window k."""

    with_k: bool = False  # second argument k, enumerated concretely 1..n+1
    nonneg: bool = False  # values constrained to be >= 0


class Spec:
    """A problem defined by an oracle plus the input sets used to check it."""

    def __init__(
        self,
        name,
        arity_,
        description,
        oracle,
        exhaustive,
        random_cases,
        worst,
        proof_domain=ProofDomain(),
    ):
        self.name = name
        self.arity = arity_
        self.description = description
        self.oracle = oracle
        self._exhaustive = exhaustive  # () -> iterable of arg tuples
        self._random = random_cases  # rng -> iterable of arg tuples
        self.worst = worst  # (n, rng) -> iterable of arg tuples
        self.proof_domain = proof_domain  # input space for --prove
        self._cases = None

    def cases(self):
        """Exhaustive and random cases with their expected outputs, computed once."""
        if self._cases is None:
            rng = random.Random(1234)
            ex = [(a, self.oracle(*copy_args(a))) for a in self._exhaustive()]
            rd = [(a, self.oracle(*copy_args(a))) for a in self._random(rng)]
            self._cases = (ex, rd)
        return self._cases

    def verify(self, fn) -> tuple[Counterexample | None, int]:
        """First counterexample in (exhaustive, then random) order, or None."""
        ex, rd = self.cases()
        for args, expected in itertools.chain(ex, rd):
            got = run_safe(fn, args)
            if got != ("ok", expected):
                return Counterexample(args, expected, got), 0
        return None, len(ex) + len(rd)

    def agrees(self, fn, cex: Counterexample) -> bool:
        return run_safe(fn, cex.args) == ("ok", cex.expected)


NAN = float("nan")  # one shared object: identity matters for set()
UNHASHABLE = [0]


def oracle_nearest(a):
    # r_i = max{ j < i : a_j < a_i }, or -1 if no such j
    return [max((j for j in range(i) if a[j] < a[i]), default=-1) for i in range(len(a))]


def oracle_window(a, k):
    # maximum of every length-k window a[i..i+k-1]; empty when k > len(a)
    return [max(a[i : i + k]) for i in range(len(a) - k + 1)]


def oracle_histogram(h):
    # max over intervals [i, j] of min(h[i..j]) * (j - i + 1); 0 for empty input
    return max(
        (min(h[i : j + 1]) * (j - i + 1) for i in range(len(h)) for j in range(i, len(h))),
        default=0,
    )


def oracle_duplicate(a):
    # exists i < j with a[i] == a[j]  (Python ==, so NaN != NaN, 1 == True)
    return any(a[i] == a[j] for i in range(len(a)) for j in range(i + 1, len(a)))


def shapes(n: int, rng: random.Random, low: int = 0) -> list[list]:
    """Adversarial shapes: different algorithms hit their worst case on different
    ones, so cost is the maximum over all of them."""
    return [
        list(range(low, low + n)),  # increasing
        list(range(low + n, low, -1)),  # decreasing
        [low + 1] * n,  # constant (ties everywhere)
        [low + (i % 2) for i in range(n)],  # zig-zag
        [rng.randint(low, low + 50) for _ in range(n)],
    ]


SPECS: dict[str, Spec] = {
    "nearest": Spec(
        "nearest",
        1,
        "index of nearest strictly smaller element to the left, or -1",
        oracle_nearest,
        lambda: ((a,) for a in lists((-1, 0, 1), 0, 6)),
        lambda rng: [
            ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))],) for _ in range(300)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
    ),
    "window": Spec(
        "window",
        2,
        "maximum of every window of size k (k >= 1)",
        oracle_window,
        lambda: ((a, k) for a in lists((-1, 0, 1), 0, 6) for k in range(1, len(a) + 2)),
        lambda rng: [
            (a, rng.randint(1, len(a) + 1))
            for a in ([rng.randint(-10, 10) for _ in range(rng.randint(0, 30))] for _ in range(300))
        ],
        lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)],
        ProofDomain(with_k=True),
    ),
    "histogram": Spec(
        "histogram",
        1,
        "largest rectangle under a histogram of heights >= 0",
        oracle_histogram,
        lambda: ((h,) for h in lists((0, 1, 2, 3), 0, 6)),
        lambda rng: [
            ([rng.randint(0, 20) for _ in range(rng.randint(0, 25))],) for _ in range(200)
        ],
        lambda n, rng: [(s,) for s in shapes(n, rng)],
        ProofDomain(nonneg=True),
    ),
    "duplicate": Spec(
        "duplicate",
        1,
        "does any pair i < j satisfy a[i] == a[j]? (any objects)",
        oracle_duplicate,
        # 1 == True, a shared NaN object, a string and an unhashable list
        lambda: ((a,) for a in lists((0, 1, True, NAN, "a", UNHASHABLE), 0, 4)),
        lambda rng: [
            (
                [
                    rng.choice((0, 1, 2, True, NAN, "a", UNHASHABLE, float("nan")))
                    for _ in range(rng.randint(0, 12))
                ],
            )
            for _ in range(300)
        ],
        lambda n, rng: [
            (list(range(n)),),
            (list(range(n, 0, -1)),),
            (rng.sample(range(10 * n), n),),
        ],
    ),
}

# ============================================================================
# 2. Implementation library (sources, so AIR and mutation can read them)
# ============================================================================


@dataclass
class Impl:
    name: str
    spec: str
    decoy: bool
    src: str
    origin: str = ""  # for mutants/synthesized: what they came from
    fn: Callable | None = None

    def __post_init__(self):
        self.src = self.src.strip("\n") + "\n"
        self.origin = self.origin or self.name
        if self.fn is None:
            self.fn = load(self.src, self.name)


LIBRARY_SOURCES = [
    # ---- nearest smaller -------------------------------------------------
    (
        "nearest_scan",
        "nearest",
        False,
        """
def nearest_scan(a):
    result = []
    for i in range(len(a)):
        j = i - 1
        while j >= 0 and a[j] >= a[i]:
            j -= 1
        result.append(j)
    return result
""",
    ),
    (
        "nearest_stack",
        "nearest",
        False,
        """
def nearest_stack(a):
    stack = []
    result = []
    for i, x in enumerate(a):
        while stack and a[stack[-1]] >= x:
            stack.pop()
        result.append(stack[-1] if stack else -1)
        stack.append(i)
    return result
""",
    ),
    (
        "nearest_leq_decoy",
        "nearest",
        True,
        """
def nearest_leq_decoy(a):
    stack = []
    result = []
    for i, x in enumerate(a):
        while stack and a[stack[-1]] > x:
            stack.pop()
        result.append(stack[-1] if stack else -1)
        stack.append(i)
    return result
""",
    ),
    # ---- sliding-window maximum ----------------------------------------
    (
        "window_scan",
        "window",
        False,
        """
def window_scan(a, k):
    result = []
    for i in range(len(a) - k + 1):
        best = a[i]
        for j in range(i + 1, i + k):
            if a[j] > best:
                best = a[j]
        result.append(best)
    return result
""",
    ),
    (
        "window_heap",
        "window",
        False,
        """
def window_heap(a, k):
    heap = []
    result = []
    for i, x in enumerate(a):
        heapq.heappush(heap, (-x, i))
        while heap and heap[0][1] <= i - k:
            heapq.heappop(heap)
        if i >= k - 1:
            result.append(-heap[0][0])
    return result
""",
    ),
    (
        "window_deque",
        "window",
        False,
        """
def window_deque(a, k):
    q = deque()
    result = []
    for i, x in enumerate(a):
        while q and q[0] <= i - k:
            q.popleft()
        while q and a[q[-1]] <= x:
            q.pop()
        q.append(i)
        if i >= k - 1:
            result.append(a[q[0]])
    return result
""",
    ),
    (
        "window_noexpiry_decoy",
        "window",
        True,
        """
def window_noexpiry_decoy(a, k):
    q = deque()
    result = []
    for i, x in enumerate(a):
        while q and a[q[-1]] <= x:
            q.pop()
        q.append(i)
        if i >= k - 1:
            result.append(a[q[0]])
    return result
""",
    ),
    # ---- largest rectangle in a histogram ------------------------------
    (
        "hist_intervals",
        "histogram",
        False,
        """
def hist_intervals(h):
    best = 0
    for i in range(len(h)):
        low = h[i]
        for j in range(i, len(h)):
            if h[j] < low:
                low = h[j]
            if low * (j - i + 1) > best:
                best = low * (j - i + 1)
    return best
""",
    ),
    (
        "hist_stack",
        "histogram",
        False,
        """
def hist_stack(h):
    stack = []
    best = 0
    n = len(h)
    for i in range(n + 1):
        current = h[i] if i < n else 0
        while stack and h[stack[-1]] > current:
            j = stack.pop()
            left = stack[-1] if stack else -1
            best = max(best, h[j] * (i - left - 1))
        stack.append(i)
    return best
""",
    ),
    (
        "hist_width_decoy",
        "histogram",
        True,
        """
def hist_width_decoy(h):
    stack = []
    best = 0
    n = len(h)
    for i in range(n + 1):
        current = h[i] if i < n else 0
        while stack and h[stack[-1]] > current:
            j = stack.pop()
            left = stack[-1] if stack else -1
            best = max(best, h[j] * (i - left))
        stack.append(i)
    return best
""",
    ),
    # ---- duplicate detection -------------------------------------------
    (
        "dup_pairs",
        "duplicate",
        False,
        """
def dup_pairs(a):
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[i] == a[j]:
                return True
    return False
""",
    ),
    # The rewrite proposed in the original conversation: wrong for a shared NaN
    # object (set() checks identity first) and raises on unhashable elements.
    (
        "dup_set_decoy",
        "duplicate",
        True,
        """
def dup_set_decoy(a):
    return len(set(a)) != len(a)
""",
    ),
    # Guarded rewrite: skip NaN-like values (x != x never equal anything under ==),
    # and fall back to the exact pairwise scan if any element is unhashable.
    # Preconditions: hash consistent with ==, == reflexive for non-NaN values,
    # and == free of side effects (the number/order of == calls changes).
    (
        "dup_guarded",
        "duplicate",
        False,
        """
def dup_guarded(a):
    seen = set()
    try:
        for x in a:
            if x != x:
                continue
            if x in seen:
                return True
            seen.add(x)
        return False
    except TypeError:
        for i in range(len(a)):
            for j in range(i + 1, len(a)):
                if a[i] == a[j]:
                    return True
        return False
""",
    ),
]

# ============================================================================
# 3. AIR - operational intermediate representation (tree-sitter)
# ============================================================================
#
# Everything structural goes through the tree-sitter Python grammar: AIR
# extraction, canonical serialization (raw / normalized hashes) and mutation.
# Mutations are source-preserving rewrites over byte ranges, so formatting and
# comments survive; Python's own compiler is used only to *run* programs.

PUSH_METHODS = {"append", "appendleft", "add"}
POP_METHODS = {"pop", "popleft", "remove", "discard"}
HEAP_PUSH = {"heappush"}
HEAP_POP = {"heappop", "heapreplace", "heappushpop"}
MIRROR = {"<": ">", ">": "<", "<=": ">=", ">=": "<="}
PATTERN_TYPES = {
    "pattern_list",
    "tuple_pattern",
    "list_pattern",
    "tuple",
    "list",
    "parenthesized_expression",
    "list_splat_pattern",
}


def _make_parser() -> Parser:
    try:
        return Parser(PY_LANGUAGE)  # py-tree-sitter >= 0.22
    except TypeError:  # older bindings
        parser = Parser()
        parser.set_language(PY_LANGUAGE)
        return parser


PARSER = _make_parser()


def ts_parse(src: str, strict: bool = True):
    tree = PARSER.parse(src.encode())
    if strict and tree.root_node.has_error:
        raise SyntaxError("tree-sitter reported a parse error:\n" + src)
    return tree


def ts_text(node) -> str:
    return node.text.decode()


def ts_function(tree):
    fns = [c for c in tree.root_node.named_children if c.type == "function_definition"]
    if len(fns) != 1:
        raise ValueError(f"expected one function definition, found {len(fns)}")
    return fns[0]


def ts_walk(node):
    """Pre-order traversal (iterative)."""
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(reversed(n.children))


def same_node(a, b) -> bool:
    return (
        a is not None
        and b is not None
        and a.type == b.type
        and a.start_byte == b.start_byte
        and a.end_byte == b.end_byte
    )


def is_field(node, field: str) -> bool:
    return node.parent is not None and same_node(node.parent.child_by_field_name(field), node)


def is_variable(node) -> bool:
    """An identifier that names a variable (not `obj.attr` or `f(name=...)`)."""
    if node.type != "identifier" or node.parent is None:
        return False
    p = node.parent
    if p.type == "attribute" and is_field(node, "attribute"):
        return False
    if p.type == "keyword_argument" and is_field(node, "name"):
        return False
    if p.type == "function_definition" and is_field(node, "name"):
        return False
    return True


def identifiers_in(node) -> set[str]:
    return {ts_text(n) for n in ts_walk(node) if is_variable(n)}


def target_identifiers(node):
    """Names bound by an assignment target; `a[i] = ...` and `o.x = ...` bind none."""
    if node is None:
        return
    if node.type == "identifier":
        yield ts_text(node)
    elif node.type in PATTERN_TYPES:
        for c in node.named_children:
            yield from target_identifiers(c)


def param_names(fn) -> list[str]:
    names = []
    for p in fn.child_by_field_name("parameters").named_children:
        if p.type == "identifier":
            names.append(ts_text(p))
        else:
            name = p.child_by_field_name("name")
            ident = (
                name
                if name is not None
                else next((c for c in p.named_children if c.type == "identifier"), None)
            )
            if ident is not None:
                names.append(ts_text(ident))
    return names


ANNOTATION_PREFIXES = {"typing", "collections", "abc", "Optional"}
LIST_ANNOTATIONS = ("list", "List", "tuple", "Tuple", "Sequence", "MutableSequence")
HASH_ANNOTATIONS = (
    "dict",
    "set",
    "frozenset",
    "Mapping",
    "MutableMapping",
    "Set",
    "AbstractSet",
    "MutableSet",
    "Counter",
    "defaultdict",
    "OrderedDict",
    "ChainMap",
)


def annotated_kinds(fn) -> dict[str, str]:
    """Container kind of parameters from their annotation or default value:
    `table: dict` is a hash even when subscripted, `items: list` is a list even
    when it is never indexed."""
    found = {}
    for p in fn.child_by_field_name("parameters").named_children:
        name = p.child_by_field_name("name")
        if name is None:
            name = next((c for c in p.named_children if c.type == "identifier"), None)
        if name is None:
            continue
        ann = p.child_by_field_name("type")
        default = p.child_by_field_name("value")
        ann_ids = re.findall(r"[A-Za-z_][A-Za-z_0-9]*", ts_text(ann)) if ann else []
        # skip qualifiers: typing.Mapping, collections.abc.Set, Optional[dict]
        head = next((w for w in ann_ids if w not in ANNOTATION_PREFIXES), "")
        kind = (
            "hash"
            if head in HASH_ANNOTATIONS
            else "list"
            if head in LIST_ANNOTATIONS
            else AIRExtractor._kind_of(default)
        )
        if kind in ("hash", "list"):
            found[ts_text(name)] = kind
    return found


def slice_is_constant(node) -> bool:
    """`a[:8]`, `a[2:5]`, `a[-3:]`: at most a literal number of elements."""
    parts = [[]]
    for c in node.children:
        if c.type == ":":
            parts.append([])
        else:
            parts[-1].append(c)
    if len(parts) < 2:
        return False

    def literal(xs):
        if len(xs) != 1:
            return None
        n = xs[0]
        if n.type == "integer":
            return int(ts_text(n), 0)
        if n.type == "unary_operator" and ts_text(n).lstrip("-+").isdigit():
            return int(ts_text(n))
        return None

    start, stop = parts[0], parts[1]
    k = literal(stop) if stop else None
    if k is not None:  # [:K], [J:K], [-J:-K]
        j = literal(start) if start else 0
        return j is not None and (j < 0) == (k < 0)
    if not stop and start:  # [-K:]
        k = literal(start)
        return k is not None and k < 0
    return False


def function_locals(fn) -> list[str]:
    names = param_names(fn)
    binders = {
        "assignment": "left",
        "augmented_assignment": "left",
        "for_statement": "left",
        "for_in_clause": "left",
        "named_expression": "name",
    }
    for n in ts_walk(fn):
        field_name = binders.get(n.type)
        if field_name:
            for name in target_identifiers(n.child_by_field_name(field_name)):
                if name not in names:
                    names.append(name)
    return names


def comparison_parts(node):
    """(left, op, right) for a single binary comparison with an ordering op."""
    if node.type != "comparison_operator" or len(node.children) != 3:
        return None
    left, op, right = node.children
    return (left, op.type, right) if op.type in MIRROR else None


# ---- AIR ---------------------------------------------------------------------

DEF_TYPES = {"function_definition", "class_definition", "lambda", "decorated_definition"}
COMPREHENSIONS = {
    "list_comprehension",
    "set_comprehension",
    "dictionary_comprehension",
    "generator_expression",
}
SELF_NAMES = {"self", "cls"}
LINEAR_BUILTINS = {"sum", "max", "min", "sorted", "any", "all", "list", "set", "tuple", "frozenset"}
SEQUENCE_METHODS = {
    "append",
    "pop",
    "insert",
    "index",
    "count",
    "extend",
    "sort",
    "popleft",
    "appendleft",
}
AGGREGATE_RE = re.compile(r"(sum|max|min|any|all)\(")
HASH_CTORS = {"set", "dict", "frozenset", "Counter", "defaultdict", "OrderedDict"}


@dataclass
class LoopInfo:
    index: int
    kind: str
    depth: int
    parent: LoopInfo | None
    header: str
    extent: str
    node: object
    var: str = ""
    line: int = 0
    amortized: bool = False
    reason: str = ""

    def chain(self):
        loop = self
        while loop is not None:
            yield loop
            loop = loop.parent


@dataclass
class AIR:
    function: str
    line: int
    params: list
    loops: list
    states: list
    containers: dict
    heap: bool
    naive_bound: str
    bound: str
    evidence: list = field(default_factory=list)
    hidden: list = field(default_factory=list)
    hints: list = field(default_factory=list)
    uncertainties: list = field(default_factory=list)


def format_bound(factors: list[str], log: bool) -> str:
    if not factors:
        return "O(log n)" if log else "O(1)"
    counts = Counter(factors)
    parts = []
    for name in sorted(counts, key=lambda s: (s != "n", s)):
        parts.append(name if counts[name] == 1 else f"{name}^{counts[name]}")
    return "O(" + "*".join(parts) + (" log n" if log else "") + ")"


def call_target(call):
    """For `c.method(...)` -> (c, method); for `heapq.f(c, ...)` -> (c, f)."""
    func = call.child_by_field_name("function")
    if func is None or func.type != "attribute":
        return None
    obj = func.child_by_field_name("object")
    attr = ts_text(func.child_by_field_name("attribute"))
    if obj.type != "identifier":
        return None
    if ts_text(obj) == "heapq":
        args = call.child_by_field_name("arguments").named_children
        if args and args[0].type == "identifier" and attr in HEAP_PUSH | HEAP_POP:
            return ts_text(args[0]), attr
        return None
    return ts_text(obj), attr


def positional_args(call) -> list:
    args = call.child_by_field_name("arguments")
    if args is None:
        return []
    if args.type == "generator_expression":  # f(x for x in a)
        return [args]
    return [a for a in args.named_children if a.type not in ("keyword_argument", "comment")]


def own_walk(node):
    """Pre-order traversal that does not enter nested defs, classes or lambdas."""
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(reversed([c for c in n.children if c.type not in DEF_TYPES]))


def line_of(node) -> int:
    return node.start_point[0] + 1


class AIRExtractor:
    """AIR for one function (or the top-level code of a module) from its
    tree-sitter node: loop nest with extents (comprehensions included), state
    variables, container push/pop sites, the amortization rule, hidden linear
    work inside loops, and pattern-based optimization hints. Nested functions,
    classes and lambdas are not entered; they are analyzed on their own."""

    def __init__(self, node, name: str | None = None):
        self.root = node
        if node.type == "function_definition":
            self.body = node.child_by_field_name("body")
            self.params = param_names(node)
            self.name = name or ts_text(node.child_by_field_name("name"))
            self.short_name = ts_text(node.child_by_field_name("name"))
        else:
            self.body, self.params = node, []
            self.name = self.short_name = name or "<module>"
        self.size_params = [p for p in self.params if p not in SELF_NAMES]
        self.seq_params = self._sequence_params()
        self.kinds = self._variable_kinds()
        self.loops: list[LoopInfo] = []
        self.stack: list[LoopInfo] = []
        self.ops: list[tuple[str, str, tuple]] = []
        self.states: set[str] = set()
        self.hidden: list[dict] = []
        self.heap = False
        self.heap_in_loop = False
        self.has_try = False
        self.recursive = False

    # -- pre-passes -----------------------------------------------------------
    def _walk(self):
        for child in self.body.children:
            if child.type not in DEF_TYPES:
                yield from own_walk(child)

    def _sequence_params(self) -> set[str]:
        """Parameters used as sequences: len(p), enumerate(p), p[...], `for x in p`."""
        seq = set()
        for n in self._walk():
            if n.type == "call":
                func = n.child_by_field_name("function")
                args = positional_args(n)
                if (
                    func.type == "identifier"
                    and ts_text(func) in ("len", "enumerate")
                    and args
                    and args[0].type == "identifier"
                ):
                    seq.add(ts_text(args[0]))
            elif n.type == "subscript":
                value = n.child_by_field_name("value")
                if value.type == "identifier":
                    seq.add(ts_text(value))
            elif n.type in ("for_statement", "for_in_clause"):
                right = n.child_by_field_name("right")
                if right is not None and right.type == "identifier":
                    seq.add(ts_text(right))
            elif n.type == "attribute" and n.parent is not None and n.parent.type == "call":
                obj = n.child_by_field_name("object")
                if (
                    obj.type == "identifier"
                    and ts_text(n.child_by_field_name("attribute")) in SEQUENCE_METHODS
                ):
                    seq.add(ts_text(obj))
        return seq & set(self.size_params)

    @staticmethod
    def _kind_of(expr) -> str | None:
        if expr is None:
            return None
        t = expr.type
        if t in ("list", "list_comprehension"):
            return "list"
        if t in ("set", "set_comprehension", "dictionary", "dictionary_comprehension"):
            return "hash"
        if t == "binary_operator" and expr.child_by_field_name("left").type == "list":
            return "list"
        if t == "call":
            func = expr.child_by_field_name("function")
            name = (
                ts_text(func)
                if func.type == "identifier"
                else (
                    ts_text(func.child_by_field_name("attribute"))
                    if func.type == "attribute"
                    else ""
                )
            )
            if name in ("list", "sorted"):
                return "list"
            if name in HASH_CTORS:
                return "hash"
            if name == "deque":
                return "deque"
        return None

    def _variable_kinds(self) -> dict[str, str]:
        """Flow-insensitive container kind per local: list, hash, deque or mixed."""
        kinds: dict[str, str] = {p: "list" for p in self.seq_params}
        if self.root.type == "function_definition":
            kinds.update(annotated_kinds(self.root))
        for n in self._walk():
            if n.type != "assignment":
                continue
            left = n.child_by_field_name("left")
            kind = self._kind_of(n.child_by_field_name("right"))
            if left is None or left.type != "identifier":
                continue
            name = ts_text(left)
            if name in kinds and kinds[name] != kind:
                kinds[name] = "mixed"
            else:
                kinds[name] = kind
        return {k: v for k, v in kinds.items() if v}

    def _extent(self, header) -> str:
        # a name used only as `obj.attr` (a flag, a config) is not a size
        objects = {
            ts_text(n) for n in own_walk(header) if n.type == "identifier" and is_field(n, "object")
        }
        plain = {
            ts_text(n) for n in own_walk(header) if is_variable(n) and not is_field(n, "object")
        }
        names = identifiers_in(header) - (objects - plain)
        if names & self.seq_params:
            return "n"
        others = sorted(names & (set(self.size_params) - self.seq_params))
        return others[0] if others else "n"

    # -- traversal ----------------------------------------------------------
    def visit(self, node):
        t = node.type
        if t in DEF_TYPES:
            return
        if t == "for_statement":
            self._loop(
                node,
                "for",
                node.child_by_field_name("right"),
                [node.child_by_field_name("body")],
                node.child_by_field_name("alternative"),
                ts_text(node.child_by_field_name("left")),
            )
            return
        if t == "while_statement":
            self._loop(
                node,
                "while",
                node.child_by_field_name("condition"),
                [node.child_by_field_name("body")],
                node.child_by_field_name("alternative"),
            )
            return
        if t in COMPREHENSIONS:
            self._comprehension(node)
            return
        if t == "try_statement":
            self.has_try = True
        elif t in ("assignment", "augmented_assignment"):
            self.states.update(target_identifiers(node.child_by_field_name("left")))
        elif t == "call":
            self._record_call(node)
        elif t == "comparison_operator":
            self._membership(node)
        elif t == "subscript":
            sub = node.child_by_field_name("subscript")
            if sub is not None and sub.type == "slice" and not slice_is_constant(sub):
                self._hidden(node, "slice copies its elements")
        for child in node.named_children:
            self.visit(child)

    def _new_loop(self, node, kind, header, var="") -> LoopInfo:
        info = LoopInfo(
            len(self.loops),
            kind,
            len(self.stack),
            self.stack[-1] if self.stack else None,
            ts_text(header),
            self._extent(header),
            node,
            var,
            line_of(node),
        )
        self.loops.append(info)
        return info

    def _loop(self, node, kind, header, bodies, alternative, var=""):
        info = self._new_loop(node, kind, header, var)
        self.visit(header)
        self.stack.append(info)
        for body in bodies:
            if body is not None:
                self.visit(body)
        self.stack.pop()
        if alternative is not None:
            self.visit(alternative)

    def _comprehension(self, node):
        """Each `for` clause is a loop nested in the previous one; the element
        expression and `if` clauses run in the innermost one."""
        pushed = 0
        for clause in node.named_children:
            if clause.type != "for_in_clause":
                continue
            header = clause.child_by_field_name("right")
            info = self._new_loop(
                clause, "comprehension", header, ts_text(clause.child_by_field_name("left"))
            )
            self.visit(header)
            self.stack.append(info)
            pushed += 1
        for child in node.named_children:
            if child.type != "for_in_clause":
                self.visit(child)
        for _ in range(pushed):
            self.stack.pop()

    def _exits_after(self, node) -> bool:
        """True when, once `node` runs, the function returns or raises before the
        innermost loop iterates again: the work then happens at most once per call."""
        stop = self.stack[-1].node
        while node is not None and not same_node(node, stop):
            if node.type in COMPREHENSIONS:
                return False  # the comprehension is the loop
            parent = node.parent
            if parent is not None and parent.type == "block":
                siblings = parent.named_children
                idx = next(i for i, c in enumerate(siblings) if same_node(c, node))
                for later in itertools.islice(siblings, idx, None):
                    if later.type in ("return_statement", "raise_statement"):
                        return True
                    if later.type in ("break_statement", "continue_statement"):
                        return False
            if parent is not None and parent.type in ("for_statement", "while_statement"):
                return False  # reached a loop body/header boundary
            node = parent
        return False

    def _hidden(self, node, why: str):
        if self.stack and not self._exits_after(node):
            self.hidden.append(
                dict(
                    line=line_of(node),
                    code=ts_text(node)[:60],
                    why=why,
                    loops=tuple(l.index for l in self.stack),
                )
            )

    def _record_call(self, call):
        func = call.child_by_field_name("function")
        args = positional_args(call)
        if func.type == "identifier":
            name = ts_text(func)
            if self.root.type == "function_definition" and name == self.short_name:
                self.recursive = True
            if name in LINEAR_BUILTINS and len(args) == 1 and args[0].type not in COMPREHENSIONS:
                self._hidden(call, f"{name}() walks its whole argument")
        elif func.type == "attribute":
            attr = ts_text(func.child_by_field_name("attribute"))
            obj = func.child_by_field_name("object")
            kind = self.kinds.get(ts_text(obj)) if obj.type == "identifier" else None
            if kind != "hash":
                if attr in ("index", "count", "remove"):
                    self._hidden(call, f".{attr}() scans the sequence")
                elif attr == "insert":
                    self._hidden(call, ".insert() shifts every later element")
                elif attr == "pop" and args and ts_text(args[0]) != "-1":
                    self._hidden(call, ".pop(i) shifts every later element")
            if attr == "copy":
                self._hidden(call, ".copy() copies the container")
        target = call_target(call)
        if target is None:
            return
        container, method = target
        loops = tuple(l.index for l in self.stack)
        if method in HEAP_PUSH | HEAP_POP:
            self.heap = True
            self.heap_in_loop |= bool(self.stack)
            self.ops.append((container, "push" if method in HEAP_PUSH else "pop", loops))
        elif method in PUSH_METHODS:
            self.ops.append((container, "push", loops))
        elif method in POP_METHODS:
            self.ops.append((container, "pop", loops))

    def _membership(self, node):
        ops = [c.type for c in node.children if not c.is_named]
        if not ({"in", "not in"} & set(ops)):
            return
        right = node.children[-1]
        if right.type == "list_comprehension" or (
            right.type == "identifier" and self.kinds.get(ts_text(right)) == "list"
        ):
            self._hidden(node, "membership test on a list scans it")

    # -- analysis -----------------------------------------------------------
    @staticmethod
    def _direct_pops(loop: LoopInfo) -> set[str]:
        """Containers popped by a top-level statement of the loop body, i.e. on
        every iteration (not under an if)."""
        popped = set()
        for stmt in loop.node.child_by_field_name("body").named_children:
            if stmt.type != "expression_statement" or not stmt.named_children:
                continue
            expr = stmt.named_children[0]
            if expr.type == "assignment":
                expr = expr.child_by_field_name("right")
            if expr is None or expr.type != "call":
                continue
            target = call_target(expr)
            if target and target[1] in POP_METHODS | HEAP_POP:
                popped.add(target[0])
        return popped

    def _amortize(self):
        """A while-loop whose condition reads container C, which pops C on every
        iteration, and whose C-pushes all sit outside it (in an enclosing loop or
        before it) runs at most (#pushes) times over the whole execution, so it
        adds no multiplicative factor to the bound."""
        for w in self.loops:
            if w.kind != "while" or w.parent is None:
                continue
            reads = identifiers_in(w.node.child_by_field_name("condition"))
            ancestors = {l.index for l in w.parent.chain()}
            for c in sorted(reads & self._direct_pops(w)):
                pushes = [loops for (name, op, loops) in self.ops if name == c and op == "push"]
                if pushes and all(
                    w.index not in loops and set(loops) <= ancestors for loops in pushes
                ):
                    w.amortized = True
                    w.reason = (
                        f"line {w.line}: while over `{c}` pops `{c}` every "
                        f"iteration and `{c}` is pushed only outside it, so "
                        f"total iterations <= total pushes"
                    )
                    break

    def _hints(self) -> list[str]:
        hints = []
        for inner in self.loops:
            outer = inner.parent
            if inner.kind != "for" or outer is None or outer.kind != "for" or not outer.var:
                continue
            header = inner.node.child_by_field_name("right")
            if not (
                header.type == "call" and ts_text(header.child_by_field_name("function")) == "range"
            ):
                continue
            first = positional_args(header)[:1]
            outer_vars = {v.strip() for v in outer.var.split(",")}
            if (
                not first
                or not (identifiers_in(first[0]) & outer_vars)
                or len(positional_args(header)) < 2
            ):
                continue
            body = ts_text(inner.node.child_by_field_name("body"))
            if "==" in body and "+" in body:
                what = "pair-sum test: a dict of complements finds it in one pass"
            elif "==" in body:
                what = (
                    "pairwise equality: a set/dict finds it in one pass (mind "
                    "hashability and NaN, see dup_guarded)"
                )
            else:
                what = (
                    "pairwise scan: consider sorting + two pointers, hashing, "
                    "or a monotonic stack/deque"
                )
            hints.append(f"line {outer.line}: pairwise loops over i < j -> {what}")
        for w in self.loops:
            if w.kind != "while" or w.amortized:
                continue
            cond = w.node.child_by_field_name("condition")
            if not any(n.type == "subscript" for n in own_walk(cond)):
                continue
            decremented = {
                ts_text(n.child_by_field_name("left"))
                for n in own_walk(w.node.child_by_field_name("body"))
                if n.type == "augmented_assignment"
                and ts_text(n.child_by_field_name("operator")) == "-="
            }
            if decremented & identifiers_in(cond):
                hints.append(
                    f"line {w.line}: backward scan for the nearest "
                    f"smaller/greater element -> a monotonic stack makes "
                    f"it O(n) overall"
                )
        seen_fixes: set = set()
        aggregate_lines = {h["line"] for h in self.hidden if AGGREGATE_RE.match(h["code"])}
        for h in self.hidden:
            if "slice" in h["why"] and h["line"] in aggregate_lines:
                continue  # max(a[i:j]): one hint covers both
            if "membership" in h["why"]:
                fix = "keep a set alongside (or instead of) the list"
            elif "shifts" in h["why"]:
                fix = "use collections.deque (popleft/appendleft)"
            elif AGGREGATE_RE.match(h["code"]):
                fix = (
                    "maintain the aggregate incrementally (running total, prefix "
                    "sums, or a monotonic deque for max/min)"
                )
            elif "slice" in h["why"] or "walks" in h["why"]:
                fix = (
                    "hoist the copy out of the loop if its input does not change, "
                    "or iterate over the original (indices, itertools.islice) "
                    "instead of copying"
                )
            elif "scans" in h["why"]:
                fix = "keep a dict of positions/counts"
            else:
                fix = "avoid repeating it inside the loop"
            key = (h["line"], fix)
            if key not in seen_fixes:
                seen_fixes.add(key)
                hints.append(f"line {h['line']}: `{h['code']}` inside a loop -> {fix}")
        return list(dict.fromkeys(hints))

    def run(self) -> AIR:
        if self.root.type == "function_definition":
            self.visit(self.body)
        else:
            for child in self.body.named_children:
                self.visit(child)
        self._amortize()
        naive = max(([l.extent for l in loop.chain()] for loop in self.loops), key=len, default=[])
        chains = [[l.extent for l in loop.chain() if not l.amortized] for loop in self.loops]
        chains += [
            [self.loops[i].extent for i in h["loops"] if not self.loops[i].amortized] + ["n"]
            for h in self.hidden
        ]
        real = max(chains, key=len, default=[])
        containers = defaultdict(Counter)
        for name, op, _ in self.ops:
            containers[name][op] += 1
        uncertain = []
        if self.has_try:
            uncertain.append("try/except fallback path included in the bound")
        if self.heap:
            uncertain.append("heap operations cost O(log n) each")
        if any(l.extent != "n" for l in self.loops):
            uncertain.append("some loop extents are bounded by a non-sequence parameter")
        if any(l.kind == "while" and not l.amortized for l in self.loops):
            uncertain.append("while-loop trip counts are assumed to be ~n")
        if self.recursive:
            uncertain.append("recursive: the bound ignores the recursion")
        return AIR(
            function=self.name,
            line=line_of(self.root),
            params=self.params,
            loops=[
                dict(
                    kind=l.kind,
                    line=l.line,
                    depth=l.depth,
                    header=l.header,
                    extent=l.extent,
                    amortized=l.amortized,
                )
                for l in self.loops
            ],
            states=sorted(self.states),
            containers={k: dict(v) for k, v in containers.items()},
            heap=self.heap,
            naive_bound=format_bound(naive, False),
            bound=format_bound(real, self.heap_in_loop),
            evidence=[l.reason for l in self.loops if l.amortized],
            hidden=[{k: v for k, v in h.items() if k != "loops"} for h in self.hidden],
            hints=self._hints(),
            uncertainties=uncertain,
        )


def extract_air(src: str) -> AIR:
    return AIRExtractor(ts_function(ts_parse(src))).run()


# ---- canonical serialization (for convergence counting) ----------------------


def serialize(node, rename: dict | None = None, orient: bool = False) -> str:
    """S-expression of the tree without whitespace or comments. With `rename`,
    variables (and the function name, under key None) are renamed; with
    `orient`, `x > y` is written as `y < x` and `x >= y` as `y <= x`."""
    rename = rename or {}
    if node.type == "comment":
        return ""
    if node.type == "identifier":
        name = ts_text(node)
        if (
            node.parent is not None
            and node.parent.type == "function_definition"
            and is_field(node, "name")
        ):
            return rename.get(None, name)
        return rename.get(name, name) if is_variable(node) else name
    if node.child_count == 0:
        return f"{node.type}:{ts_text(node)}" if node.is_named else node.type
    parts = comparison_parts(node) if orient else None
    if parts and parts[1] in (">", ">="):
        left, op, right = parts
        body = [serialize(right, rename, orient), MIRROR[op], serialize(left, rename, orient)]
    else:
        body = [serialize(c, rename, orient) for c in node.children]
    return "(" + node.type + " " + " ".join(b for b in body if b) + ")"


def oriented_order(node, local: set[str]) -> list[str]:
    """Locals in order of first appearance, reading comparisons in canonical
    orientation so that flipped variants produce the same order."""
    order: list[str] = []

    def visit(n):
        if n.type == "identifier" and is_variable(n) and ts_text(n) in local:
            if ts_text(n) not in order:
                order.append(ts_text(n))
            return
        parts = comparison_parts(n)
        children = [parts[2], parts[0]] if parts and parts[1] in (">", ">=") else n.children
        for c in children:
            visit(c)

    visit(node)
    return order


def raw_hash(src: str) -> str:
    return short_hash(serialize(ts_parse(src).root_node))


def normalized_hash(src: str) -> str:
    tree = ts_parse(src)
    fn = ts_function(tree)
    order = oriented_order(fn, set(function_locals(fn)))
    mapping: dict = {name: f"v{i}" for i, name in enumerate(order)}
    mapping[None] = "f"
    return short_hash(serialize(tree.root_node, mapping, orient=True))


# ---- source-preserving rewriting and mutation --------------------------------


def render(src: bytes, node, rename: dict, flip: Callable[[object], bool]) -> str:
    """Re-emit the source of `node`, keeping every byte between children as is
    (whitespace, comments), renaming identifiers and flipping chosen comparisons."""
    if node.type == "identifier":
        name = ts_text(node)
        if (
            node.parent is not None
            and node.parent.type == "function_definition"
            and is_field(node, "name")
        ):
            return rename.get(None, name)
        return rename.get(name, name) if is_variable(node) else name
    if node.child_count == 0:
        return src[node.start_byte : node.end_byte].decode()
    parts = comparison_parts(node)
    if parts and flip(node):
        left, op, right = parts
        return f"{render(src, right, rename, flip)} {MIRROR[op]} {render(src, left, rename, flip)}"
    out, cursor = [], node.start_byte
    for child in node.children:
        out.append(src[cursor : child.start_byte].decode())
        out.append(render(src, child, rename, flip))
        cursor = child.end_byte
    out.append(src[cursor : node.end_byte].decode())
    return "".join(out)


WORDS = [
    "alpha",
    "beta",
    "gamma",
    "delta",
    "omega",
    "tmp",
    "val",
    "idx",
    "acc",
    "buf",
    "cur",
    "pos",
    "mark",
    "node",
    "item",
    "slot",
    "lo",
    "hi",
]


def mutate(src: str, rng: random.Random) -> str:
    """Consistent alpha-renaming of locals (and the function) plus random
    `x < y` <-> `y > x` flips. Sound for side-effect-free comparison operands."""
    tree = ts_parse(src)
    fn = ts_function(tree)
    used: set[str] = set()
    mapping: dict = {}
    for name in function_locals(fn):
        while True:
            new = f"{rng.choice(WORDS)}_{rng.randrange(1000)}"
            if new not in used:
                used.add(new)
                mapping[name] = new
                break
    mapping[None] = f"fn_{rng.randrange(10**6)}"
    out = render(src.encode(), tree.root_node, mapping, lambda _n: rng.random() < 0.5)
    ts_parse(out)  # the rewrite must still parse cleanly
    return out


# ============================================================================
# 4. Cost growth by counting executed source lines
# ============================================================================


def line_cost(fn: Callable, args: tuple) -> int:
    """Executed lines inside ACL-compiled code. Builtins written in C (max over a
    slice, heapq) count as a single line: costs are a lower bound there."""
    count = 0

    def tracer(frame, event, _arg):
        nonlocal count
        if not frame.f_code.co_filename.startswith("<acl:"):
            return None
        if event == "line":
            count += 1
        return tracer

    args = copy_args(args)
    prev = sys.gettrace()
    sys.settrace(tracer)
    try:
        fn(*args)
    except Exception:  # noqa: BLE001 - decoys may raise; cost so far still counts
        pass
    finally:
        sys.settrace(prev)
    return count


def fit_slope(ns: list[int], costs: list[float]) -> float:
    """Least-squares slope of log(cost) against log(n). Zero costs are clamped
    to the smallest positive cost (or 1) so they do not break the logarithm."""
    floor = min((c for c in costs if c > 0), default=1)
    xs = [math.log(n) for n in ns]
    ys = [math.log(c if c > 0 else floor) for c in costs]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def bound_rank(bound: str) -> tuple:
    """Order static bounds: O(1) < O(n) < O(n log n) < O(n*k) < O(n^2) ..."""
    inner = bound[2:-1]
    log = inner.endswith(" log n")
    factors = inner.replace(" log n", "").split("*") if inner not in ("1", "log n") else []
    degree = sum(int(f.split("^")[1]) if "^" in f else 1 for f in factors)
    return (degree, log)


def growth_label(slope: float) -> str:
    if slope < 0.5:
        return "~1"
    if slope < 1.25:
        return "~n"
    if slope < 1.6:
        return "between n and n^2"
    return "~n^2"


@dataclass
class Growth:
    costs: list
    slope: float

    @property
    def label(self) -> str:
        return growth_label(self.slope)


def measure_growth(fn: Callable, spec: Spec, sizes: list[int]) -> Growth:
    costs = [max(line_cost(fn, args) for args in spec.worst(n, random.Random(n))) for n in sizes]
    return Growth(costs, fit_slope(sizes, costs))


# ============================================================================
# 5. CEGIS - counterexample-guided inductive synthesis over sketches
# ============================================================================


@dataclass
class Sketch:
    name: str
    holes: dict
    template: Callable[[dict], str]

    def space(self):
        keys = list(self.holes)
        for combo in itertools.product(*(self.holes[k] for k in keys)):
            yield dict(zip(keys, combo))


def frontier_template(h: dict) -> str:
    """Frontier sketch: keep a deque of candidate indices, drop dominated ones,
    optionally expire indices that left a window, emit something per step."""
    window = h["window"]
    emit = {
        "back_index": "q[-1] if q else -1",
        "front_index": "q[0] if q else -1",
        "back_value": "a[q[-1]] if q else None",
        "front_value": "a[q[0]] if q else None",
    }[h["emit"]]
    emit_stmt = (
        ["        if i >= k - 1:", f"            out.append({emit})"]
        if window
        else [f"        out.append({emit})"]
    )
    lines = [
        f"def synth({'a, k' if window else 'a'}):",
        "    q = deque()",
        "    out = []",
        "    for i, x in enumerate(a):",
    ]
    if window:
        lines += ["        while q and q[0] <= i - k:", "            q.popleft()"]
    lines += [f"        while q and a[q[-1]] {h['pop']} x:", "            q.pop()"]
    if h["when"] == "before":
        lines += emit_stmt
    lines.append("        q.append(i)")
    if h["when"] == "after":
        lines += emit_stmt
    lines.append("    return out")
    return "\n".join(lines) + "\n"


def resolve_template(h: dict) -> str:
    """Resolve-on-pop sketch: when an element is popped, compute a value for the
    interval it dominated, then aggregate with max."""
    return (
        "\n".join(
            [
                "def synth(h):",
                "    st = []",
                "    best = 0",
                "    n = len(h)",
                "    for i in range(n + 1):",
                f"        cur = h[i] if i < n else {h['sentinel']}",
                f"        while st and h[st[-1]] {h['pop']} cur:",
                "            j = st.pop()",
                "            left = st[-1] if st else -1",
                f"            best = max(best, h[j] * ({h['width']}))",
                "        st.append(i)",
                "    return best",
            ]
        )
        + "\n"
    )


SKETCHES = [
    Sketch(
        "frontier",
        {
            "window": [False, True],
            "pop": ["<", "<=", ">", ">="],
            "when": ["before", "after"],
            "emit": ["back_index", "front_index", "back_value", "front_value"],
        },
        frontier_template,
    ),
    Sketch(
        "resolve",
        {
            "sentinel": ["0", "-1", "float('inf')"],
            "pop": ["<", "<=", ">", ">="],
            "width": ["i - left - 1", "i - left", "i - j", "j - left"],
        },
        resolve_template,
    ),
]


@dataclass
class Solution:
    sketch: str
    holes: dict
    src: str
    fn: Callable
    checked: int


@dataclass
class CegisResult:
    spec: str
    stats: Counter
    trace: list  # (sketch, holes, counterexample) for every new cex
    solutions: list


def cegis(spec: Spec, sketches: list[Sketch]) -> CegisResult:
    counterexamples: list[Counterexample] = []
    trace = []
    solutions = []
    stats = Counter()
    for sketch in sketches:
        for holes in sketch.space():
            stats["candidates"] += 1
            src = sketch.template(holes)
            fn = load(src, f"synth:{spec.name}:{stats['candidates']}")
            if arity(fn) != spec.arity:
                stats["pruned by type (arity)"] += 1
                continue
            # Inductive step: the candidate must agree with every counterexample
            # found so far. This is cheap and rejects most of the space.
            if not all(spec.agrees(fn, cex) for cex in counterexamples):
                stats["pruned by known counterexamples"] += 1
                continue
            # Verification step: bounded-exhaustive, then random inputs.
            stats["verifier calls"] += 1
            cex, checked = spec.verify(fn)
            if cex is None:
                solutions.append(Solution(sketch.name, holes, src, fn, checked))
            else:
                counterexamples.append(cex)
                trace.append((sketch.name, holes, cex))
    stats["counterexamples learned"] = len(counterexamples)
    stats["solutions"] = len(solutions)
    return CegisResult(spec.name, stats, trace, solutions)


# ============================================================================
# 6. Behavioural signatures (spec-independent) for convergence
# ============================================================================

PROBES = {
    1: [(a,) for a in lists((0, 1, 2), 0, 6)],
    2: [(a, k) for a in lists((0, 1, 2), 0, 5) for k in range(1, len(a) + 2)],
}


def behaviour_signature(fn: Callable) -> str:
    h = hashlib.sha256()
    for args in PROBES[arity(fn)]:
        h.update(repr(run_safe(fn, args)).encode())
    return h.hexdigest()[:12]


# ============================================================================
# 9. Standalone tool: analyze any Python program
# ============================================================================
#
#   quadfix analyze FILE            static analysis of every function (tree-sitter;
#                                  works on files with syntax errors too)
#   quadfix analyze FILE --run      also import the module and, for module-level
#                                  functions: identify known problems by behaviour,
#                                  measure cost growth, propose verified rewrites
#   quadfix analyze FILE --rewrite OUT   write a patched copy (implies --run)
#
# Importing runs the file's top-level code (under __name__ != "__main__"), so
# --run is opt-in. Every call into the target is line-budgeted to stop runaways.

TRACKED_FILES: set[str] = set()


class BudgetExceeded(Exception):
    pass


def trace_run(fn: Callable, args: tuple, budget: int | None = None):
    """Run fn under a line tracer that counts lines executed in ACL-compiled or
    tracked code. Returns (behaviour, line_count); aborts past `budget` lines."""
    count = 0

    def tracer(frame, event, _arg):
        nonlocal count
        name = frame.f_code.co_filename
        if not (name.startswith("<acl:") or name in TRACKED_FILES):
            return None
        if event == "line":
            count += 1
            if budget is not None and count > budget:
                raise BudgetExceeded(f"more than {budget} lines")
        return tracer

    args = copy_args(args)
    prev = sys.gettrace()
    sys.settrace(tracer)
    try:
        result = ("ok", fn(*args))
    except BudgetExceeded:
        result = ("raise", "BudgetExceeded")
    except Exception as exc:  # noqa: BLE001
        result = ("raise", type(exc).__name__)
    finally:
        sys.settrace(prev)
    return result, count


@dataclass
class TargetFunction:
    qualname: str
    node: object
    in_class: bool
    module_level: bool


def discover_functions(tree) -> list[TargetFunction]:
    """Every function/method, with a qualified name, plus <module> if the
    top-level code itself contains loops."""
    found = []

    def visit(node, prefix, in_class, top):
        for child in node.named_children:
            inner = child
            if child.type == "decorated_definition":
                inner = child.child_by_field_name("definition")
            if inner is None:
                continue
            if inner.type == "function_definition":
                name = ts_text(inner.child_by_field_name("name"))
                q = f"{prefix}{name}"
                found.append(TargetFunction(q, inner, in_class, top))
                visit(inner.child_by_field_name("body"), q + ".", False, False)
            elif inner.type == "class_definition":
                name = ts_text(inner.child_by_field_name("name"))
                visit(inner.child_by_field_name("body"), f"{prefix}{name}.", True, False)
            elif inner.type not in COMPREHENSIONS:
                visit(inner, prefix, in_class, top)

    visit(tree.root_node, "", False, True)
    root = tree.root_node
    if any(
        n.type in {"for_statement", "while_statement"} | COMPREHENSIONS
        for c in root.named_children
        if c.type not in DEF_TYPES
        for n in own_walk(c)
    ):
        found.insert(0, TargetFunction("<module>", root, False, True))
    return found


def parse_errors(tree) -> list[str]:
    errors = []
    for n in ts_walk(tree.root_node):
        if n.type == "ERROR" or n.is_missing:
            what = f"missing {n.type!r}" if n.is_missing else "unparsable code"
            errors.append(f"line {line_of(n)}: {what}")
    return errors[:20]


def load_target(path: str, src: str):
    """Import the program as a module (not as __main__) and return its namespace."""
    import os
    import types

    TRACKED_FILES.add(path)
    module = types.ModuleType("acl_target")
    module.__file__ = path
    # dataclasses, typing.get_type_hints and pickle look the defining module
    # up in sys.modules; without this `@dataclass` under `from __future__
    # import annotations` fails to import.
    sys.modules[module.__name__] = module
    directory = os.path.dirname(os.path.abspath(path)) if not path.startswith("<") else "."
    if directory not in sys.path:
        sys.path.insert(0, directory)
    exec(compile(src, path, "exec"), module.__dict__)  # noqa: S102 - opt-in --run
    return module.__dict__


def required_arity(fn: Callable) -> int | None:
    try:
        params = inspect.signature(fn).parameters.values()
    except (TypeError, ValueError):
        return None
    if any(p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD) for p in params):
        return None
    return sum(
        1
        for p in params
        if p.default is p.empty and p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)
    )


def identify(fn: Callable, budget: int) -> tuple[str | None, int, str]:
    """Which built-in specification does fn compute? Checked by running it on the
    spec's full bounded-exhaustive + random case set (line-budgeted)."""
    n_args = required_arity(fn)
    notes = []
    for spec in SPECS.values():
        if spec.arity != n_args:
            continue
        ex, rd = spec.cases()
        checked = 0
        for args, expected in itertools.chain(ex, rd):
            got, _ = trace_run(fn, args, budget)
            if got != ("ok", expected):
                notes.append(f"not {spec.name}: {Counterexample(args, expected, got)}")
                break
            checked += 1
        else:
            return spec.name, checked, ""
    return None, 0, "; ".join(notes[:2])


def guess_inputs(fn: Callable) -> Callable | None:
    """Default input model for growth measurement: a list of ints, plus k = n/4
    for a second argument. Used only if the function accepts it."""
    n_args = required_arity(fn)
    if n_args == 1:
        model = lambda n, rng: [(s,) for s in shapes(n, rng)]
    elif n_args == 2:
        model = lambda n, rng: [(s, max(1, n // 4)) for s in shapes(n, rng)]
    else:
        return None
    ok = all(trace_run(fn, args, 100_000)[0][0] == "ok" for args in model(8, random.Random(0)))
    return model if ok else None


def measure_target(fn: Callable, model: Callable, sizes: list[int], budget: int) -> dict:
    costs, used = [], []
    for n in sizes:
        worst, aborted = 0, False
        for args in model(n, random.Random(n)):
            got, count = trace_run(fn, args, budget)
            worst = max(worst, count)
            aborted |= got == ("raise", "BudgetExceeded")
        if aborted:
            break
        costs.append(worst)
        used.append(n)
    if len(used) < 2:
        return dict(sizes=used, costs=costs, slope=None, label="over line budget")
    slope = fit_slope(used, costs)
    return dict(sizes=used, costs=costs, slope=round(slope, 2), label=growth_label(slope))


def time_growth(fn: Callable, model: Callable, sizes: list[int], limit: float = 0.5) -> dict:
    """Wall-clock growth at larger sizes. Used when line counts may miss work
    done inside C builtins (slices, max over a slice, list.pop(0), `in` on lists).
    Stops once a single call takes longer than `limit` seconds."""
    import time

    used, costs = [], []
    for n in sizes:
        worst = 0.0
        for args in model(n, random.Random(n)):
            args = copy_args(args)
            start = time.perf_counter()
            try:
                fn(*args)
            except Exception:  # noqa: BLE001
                pass
            worst = max(worst, time.perf_counter() - start)
        used.append(n)
        costs.append(worst)
        if worst > limit:
            break
    if len(used) < 3 or min(costs) <= 0:
        return dict(sizes=used, seconds=costs, slope=None, label="too fast to time")
    slope = fit_slope(used, costs)
    return dict(
        sizes=used,
        seconds=[round(c, 5) for c in costs],
        slope=round(slope, 2),
        label=growth_label(slope),
    )


def degree(label_or_bound: str) -> int:
    if label_or_bound.startswith("O("):
        return bound_rank(label_or_bound)[0]
    return {"~1": 0, "~n": 1, "between n and n^2": 1, "~n^2": 2}.get(label_or_bound, 0)


_REPLACEMENTS: dict[str, tuple[str, str]] = {}


def replacement_for(spec_name: str) -> tuple[str, str] | None:
    """(source, origin) of a verified linear replacement: CEGIS first, otherwise
    the best non-decoy library implementation."""
    if spec_name not in _REPLACEMENTS:
        result = cegis(SPECS[spec_name], SKETCHES)
        if result.solutions:
            _REPLACEMENTS[spec_name] = (result.solutions[0].src, "synthesized by CEGIS")
        else:
            library = []
            for name, spec, decoy, src in LIBRARY_SOURCES:
                if spec == spec_name and not decoy:
                    g = measure_growth(load(src, f"rank:{name}"), SPECS[spec], [50, 100, 200])
                    library.append((g.slope, bound_rank(extract_air(src).bound), name, src))
            _slope, _rank, name, src = min(library)
            _REPLACEMENTS[spec_name] = (src.strip("\n") + "\n", f"library {name}")
    return _REPLACEMENTS[spec_name]


def splice_function(src: str, fn_node, replacement_src: str) -> str:
    """New text for fn_node: original header (signature, annotations, decorators
    outside the node) and docstring, with the replacement's body, its parameters
    renamed to the target's, re-indented to the target's body column."""
    target_params = param_names(fn_node)
    rep_tree = ts_parse(replacement_src)
    rep_fn = ts_function(rep_tree)
    rep_params = param_names(rep_fn)
    used_globals = {ts_text(n) for n in ts_walk(rep_fn) if is_variable(n)} - set(
        function_locals(rep_fn)
    )
    if set(target_params) & used_globals:
        raise ValueError(
            f"parameter names {set(target_params) & used_globals} would "
            f"shadow names the replacement uses"
        )
    rename = dict(zip(rep_params, target_params))
    rendered = render(replacement_src.encode(), rep_tree.root_node, rename, lambda _n: False)
    rep_body = ts_function(ts_parse(rendered)).child_by_field_name("body")
    body_text = rendered.encode()[rep_body.start_byte : rep_body.end_byte].decode()
    rep_col = rep_body.start_point[1]

    data = src.encode()
    body = fn_node.child_by_field_name("body")
    col = body.start_point[1]
    stmts = body.named_children
    keep_until = body.start_byte
    if (
        stmts
        and stmts[0].type == "expression_statement"
        and stmts[0].named_children
        and stmts[0].named_children[0].type == "string"
    ):
        keep_until = stmts[1].start_byte if len(stmts) > 1 else None
    head = (
        data[fn_node.start_byte : keep_until].decode()
        if keep_until is not None
        else data[fn_node.start_byte : stmts[0].end_byte].decode() + "\n" + " " * col
    )
    lines = body_text.split("\n")
    lines = [lines[0]] + [(" " * col + l[rep_col:]) if l.strip() else "" for l in lines[1:]]
    return head + "\n".join(lines)


def ensure_imports(src: str, needed: dict[str, str]) -> str:
    """Insert import lines for names the replacements use, after any module
    docstring and __future__ imports, unless the module already binds them."""
    tree = ts_parse(src, strict=False)
    bound = {
        ts_text(n)
        for n in ts_walk(tree.root_node)
        if n.type in ("dotted_name", "identifier")
        and n.parent is not None
        and n.parent.type in ("import_statement", "import_from_statement", "aliased_import")
    }
    missing = [line for name, line in needed.items() if name not in bound]
    if not missing:
        return src
    insert_at = 0
    for child in tree.root_node.named_children:
        is_doc = (
            child.type == "expression_statement"
            and child.named_children
            and child.named_children[0].type == "string"
        )
        if is_doc or child.type in ("future_import_statement", "comment"):
            insert_at = child.end_byte
        else:
            break
    block = "\n".join(missing)
    if insert_at == 0:
        return block + "\n" + src
    data = src.encode()
    return data[:insert_at].decode() + "\n" + block + data[insert_at:].decode()


def analyze_program(path: str, src: str, opts) -> dict:
    tree = ts_parse(src, strict=False)
    report = dict(
        file=path, parse_errors=parse_errors(tree), functions=[], rewrites=[], import_error=None
    )
    targets = discover_functions(tree)
    if opts.function:
        wanted = set(opts.function)
        targets = [
            t for t in targets if t.qualname in wanted or t.qualname.split(".")[-1] in wanted
        ]
    namespace = None
    if opts.run:
        try:
            namespace = load_target(path, src)
        except BaseException as exc:  # noqa: BLE001 - report, don't crash
            report["import_error"] = f"{type(exc).__name__}: {exc}"
    user_model = eval(opts.input_gen, {"random": random}) if opts.input_gen else None  # noqa: S307
    edits = []
    originals: dict[str, Callable] = {}
    prove_n = getattr(opts, "prove", None)
    prove_timeout = getattr(opts, "prove_timeout", 60.0)
    for t in targets:
        air = AIRExtractor(t.node, t.qualname).run()
        entry = dict(
            name=t.qualname,
            line=air.line,
            params=air.params,
            loops=len(air.loops),
            amortized_loops=sum(l["amortized"] for l in air.loops),
            nested_loop_bound=air.naive_bound,
            estimated_bound=air.bound,
            amortization=air.evidence,
            hidden_costs=air.hidden,
            hints=air.hints,
            caveats=air.uncertainties,
            dynamic=None,
        )
        report["functions"].append(entry)
        if namespace is None or t.qualname == "<module>":
            continue
        dyn: dict = {}
        entry["dynamic"] = dyn
        fn = namespace.get(t.qualname) if t.module_level else None
        if not inspect.isfunction(fn) or fn.__code__.co_filename != path:
            dyn["skipped"] = (
                "only module-level functions are executed"
                if not t.module_level
                else "not a plain function at runtime"
            )
            continue
        if (
            inspect.iscoroutinefunction(fn)
            or inspect.isasyncgenfunction(fn)
            or inspect.isgeneratorfunction(fn)
        ):
            dyn["skipped"] = "async functions and generators are not executed"
            continue
        spec_name, checked, note = identify(fn, opts.budget // 10)
        dyn["identified_as"] = spec_name
        dyn["identification"] = (
            f"matches the `{spec_name}` oracle on {checked} inputs"
            if spec_name
            else note or "no built-in spec with this arity"
        )
        model = SPECS[spec_name].worst if spec_name else user_model or guess_inputs(fn)
        if user_model is not None:
            model = user_model
        if model is None:
            dyn["growth"] = "no input model; pass --input-gen 'lambda n, rng: [(args,), ...]'"
        else:
            dyn["growth"] = measure_target(fn, model, opts.sizes, opts.budget)
            g = dyn["growth"]
            if g["slope"] is not None and degree(air.bound) > degree(g["label"]):
                dyn["note"] = (
                    "static estimate exceeds the line counts: work inside "
                    "C builtins is invisible to line counting, so timing "
                    "at larger sizes too"
                )
                dyn["timing"] = time_growth(fn, model, opts.time_sizes)
        if spec_name:
            rep_src, origin = replacement_for(spec_name)
            rep_fn = load(rep_src, f"replacement:{spec_name}")
            rep_growth = measure_target(rep_fn, SPECS[spec_name].worst, opts.sizes, opts.budget)
            dyn["replacement"] = dict(
                origin=origin, bound=extract_air(rep_src).bound, growth=rep_growth
            )
            target_slope = dyn["growth"].get("slope") if isinstance(dyn["growth"], dict) else None
            faster = target_slope is None or (rep_growth["slope"] or 9) < target_slope - 0.3
            if "timing" in dyn:
                rep_time = time_growth(rep_fn, SPECS[spec_name].worst, opts.time_sizes)
                dyn["replacement"]["timing"] = rep_time
                if dyn["timing"]["slope"] is not None and rep_time["slope"] is not None:
                    faster |= rep_time["slope"] < dyn["timing"]["slope"] - 0.3
            if not faster:
                dyn["rewrite_skipped"] = "replacement is not measurably faster"
            if prove_n is not None and not opts.rewrite:
                dyn["proof"] = prove_equivalent(
                    fn, rep_fn, SPECS[spec_name].proof_domain, prove_n, prove_timeout
                ).as_dict()
            if opts.rewrite and faster:
                try:
                    new_text = splice_function(src, t.node, rep_src)
                    edits.append(
                        (
                            t.node.start_byte,
                            t.node.end_byte,
                            new_text,
                            t.qualname,
                            spec_name,
                            origin,
                            rep_src,
                        )
                    )
                    originals[t.qualname] = fn
                except ValueError as exc:
                    dyn["rewrite_refused"] = str(exc)
    if opts.rewrite:
        report["rewrites"] = write_rewrite(path, src, edits, opts, originals)
    return report


def _rewritten_source(src: str, edits: list) -> str:
    data = src.encode()
    for start, end, text, *_ in sorted(edits, key=lambda e: e[0], reverse=True):
        data = data[:start] + text.encode() + data[end:]
    new_src = data.decode()
    needed = {}
    for *_, rep_src in edits:
        if "deque(" in rep_src:
            needed["deque"] = "from collections import deque"
        if "heapq." in rep_src:
            needed["heapq"] = "import heapq"
    return ensure_imports(new_src, needed)


def write_rewrite(
    path: str, src: str, edits: list, opts, originals: dict | None = None
) -> list[dict]:
    """Write the patched copy, then re-import it and check every rewritten
    function: against its spec (tests), for growth, and with --prove against the
    ORIGINAL function (translation validation with Z3). Rewrites that fail are
    withheld: the file is written again without them."""
    if not edits:
        return []
    prove_n = getattr(opts, "prove", None)
    prove_timeout = getattr(opts, "prove_timeout", 60.0)
    new_src = _rewritten_source(src, edits)
    ts_parse(new_src)  # must parse cleanly
    compile(new_src, opts.rewrite, "exec")  # and compile
    with open(opts.rewrite, "w", encoding="utf-8") as fh:
        fh.write(new_src)
    results = []
    namespace = load_target(opts.rewrite, new_src)
    for _s, _e, _t, qualname, spec_name, origin, _r in edits:
        fn = namespace[qualname]
        cex, checked = SPECS[spec_name].verify(fn)
        growth = measure_target(fn, SPECS[spec_name].worst, opts.sizes, opts.budget)
        entry = dict(
            function=qualname,
            spec=spec_name,
            origin=origin,
            verified=cex is None,
            checked=checked,
            counterexample=str(cex) if cex else None,
            growth=growth,
            proof=None,
            applied=True,
        )
        if prove_n is not None and originals and qualname in originals:
            proof = prove_equivalent(
                originals[qualname], fn, SPECS[spec_name].proof_domain, prove_n, prove_timeout
            )
            entry["proof"] = proof.as_dict()
            if proof.status == "counterexample":
                entry["verified"] = False
                entry["counterexample"] = "original and rewrite differ: " + proof.summary()
        results.append(entry)
    failed = {r["function"] for r in results if not r["verified"]}
    if failed:
        kept = [e for e in edits if e[3] not in failed]
        final_src = _rewritten_source(src, kept) if kept else src
        with open(opts.rewrite, "w", encoding="utf-8") as fh:
            fh.write(final_src)
        for r in results:
            r["applied"] = r["function"] not in failed
    return results


def print_report(report: dict) -> None:
    print(f"ACL analysis of {report['file']}")
    if report["parse_errors"]:
        print("  tree-sitter recovered from parse errors (analysis continues):")
        for e in report["parse_errors"]:
            print(f"    {e}")
    if report["import_error"]:
        print(f"  --run: could not import the program: {report['import_error']}")
    if not report["functions"]:
        print("  no functions or top-level loops found")
    for f in report["functions"]:
        params = ", ".join(f["params"]) or "-"
        print(f"\n-- {f['name']}  (line {f['line']})  params: {params}")
        print(
            f"   loops: {f['loops']} ({f['amortized_loops']} amortized)   "
            f"nested-loop bound: {f['nested_loop_bound']}   "
            f"estimated bound: {f['estimated_bound']}"
        )
        for e in f["amortization"]:
            print(f"   amortized: {e}")
        for h in f["hidden_costs"]:
            print(f"   hidden cost: line {h['line']}: `{h['code']}` - {h['why']}")
        for h in f["hints"]:
            print(f"   hint: {h}")
        for c in f["caveats"]:
            print(f"   caveat: {c}")
        d = f["dynamic"]
        if not d:
            continue
        if "skipped" in d:
            print(f"   run: skipped ({d['skipped']})")
            continue
        print(f"   run: {d['identification']}")
        g = d.get("growth")
        if isinstance(g, dict):
            slope = "-" if g["slope"] is None else g["slope"]
            print(
                f"   run: measured {g['label']} (slope {slope}; lines "
                f"{' '.join(map(str, g['costs']))} at n = {g['sizes']})"
            )
        elif g:
            print(f"   run: {g}")
        if "note" in d:
            print(f"   run: {d['note']}")
        if "timing" in d:
            tg = d["timing"]
            print(
                f"   run: timed {tg['label']} (slope {tg['slope']}; worst seconds "
                f"{tg['seconds']} at n = {tg['sizes']})"
            )
        if "replacement" in d:
            r = d["replacement"]
            timed = (
                f", timed {r['timing']['label']} (slope {r['timing']['slope']})"
                if "timing" in r
                else ""
            )
            print(
                f"   replacement: {r['origin']}, static {r['bound']}, measured "
                f"{r['growth']['label']} (slope {r['growth']['slope']}){timed}"
            )
        if "rewrite_skipped" in d:
            print(f"   rewrite skipped: {d['rewrite_skipped']}")
        if "rewrite_refused" in d:
            print(f"   rewrite refused: {d['rewrite_refused']}")
        if d.get("proof"):
            print(f"   proof (original vs replacement): {d['proof']['summary']}")
    for r in report["rewrites"]:
        status = (
            f"verified on {r['checked']} inputs"
            if r["verified"]
            else f"FAILED: {r['counterexample']}"
        )
        print(
            f"\n   rewrote {r['function']} ({r['spec']}, {r['origin']}): {status}; "
            f"now {r['growth']['label']} (slope {r['growth']['slope']})"
        )
        if r.get("proof"):
            print(f"     proof (original vs rewritten): {r['proof']['summary']}")
        if not r.get("applied", True):
            print("     NOT APPLIED: the output file keeps the original function")


def run_analyze(argv: list[str]) -> int:
    import json

    parser = argparse.ArgumentParser(
        prog="quadfix analyze",
        description="Analyze any Python program: loop structure and complexity "
        "bounds from tree-sitter, hidden linear work, optimization "
        "hints; with --run also behavioural identification, measured "
        "growth and verified rewrites.",
    )
    parser.add_argument("file", help="Python file to analyze, or - for stdin")
    parser.add_argument(
        "-f",
        "--function",
        action="append",
        help="only this function (name or Class.method); repeatable",
    )
    parser.add_argument(
        "--run",
        action="store_true",
        help="import the program (runs its top-level code, not "
        "__main__ blocks) and analyze module-level functions "
        "dynamically",
    )
    parser.add_argument(
        "--rewrite",
        metavar="OUT",
        help="write a copy with identified functions replaced by "
        "verified faster versions (implies --run)",
    )
    parser.add_argument(
        "--input-gen",
        metavar="EXPR",
        help="input model for growth: a Python expression for "
        "`lambda n, rng: [args_tuple, ...]` (inputs of size n)",
    )
    parser.add_argument(
        "--sizes", default="50,100,200,400", help="input sizes for growth measurement"
    )
    parser.add_argument(
        "--time-sizes",
        default="500,1000,2000,4000",
        help="larger sizes for wall-clock timing (used only when "
        "line counts may miss work done in C builtins)",
    )
    parser.add_argument(
        "--budget", type=int, default=3_000_000, help="max executed lines per call before aborting"
    )
    parser.add_argument(
        "--prove",
        nargs="?",
        type=int,
        const=5,
        default=None,
        metavar="N",
        help="prove each identified function equivalent to its "
        "replacement (with --rewrite: the rewritten function to "
        "the original) for every integer list of length <= N "
        "(default 5), using Z3; implies --run",
    )
    parser.add_argument(
        "--prove-timeout",
        type=float,
        default=60.0,
        metavar="S",
        help="seconds per proof (default 60); a timeout reports the largest length proved",
    )
    parser.add_argument("--json", action="store_true", help="machine-readable output")
    opts = parser.parse_args(argv)
    opts.sizes = [int(s) for s in opts.sizes.split(",")]
    opts.time_sizes = [int(s) for s in opts.time_sizes.split(",")]
    opts.run = opts.run or bool(opts.rewrite) or opts.prove is not None
    if opts.prove is not None:
        require_z3()
    if opts.file == "-":
        path, src = "<stdin>", sys.stdin.read()
    else:
        path = opts.file
        try:
            with open(path, encoding="utf-8") as fh:
                src = fh.read()
        except OSError as exc:
            print(f"acl: cannot read {path}: {exc}", file=sys.stderr)
            return 2
    report = analyze_program(path, src, opts)
    if opts.json:
        print(json.dumps(report, indent=2, default=str))
    else:
        print_report(report)
    failed = any(not r["verified"] for r in report["rewrites"])
    return 1 if failed else 0


# ============================================================================
# 10. Bounded equivalence proofs with Z3 (--prove; optional dependency)
# ============================================================================
#
# Testing checks a few thousand inputs drawn from tiny alphabets. A proof here
# covers EVERY integer list up to a length bound: the unmodified Python
# functions run on proxy integers backed by Z3 terms, and every branch on a
# symbolic comparison is explored by re-execution with a decision prefix (the
# technique CrossHair uses). At each path's end Z3 is asked whether the two
# behaviours can differ; "unsat" on every path is a proof for that length.
#
# Supported: int arithmetic (+, -, *, unary -, abs), comparisons, ints stored in
# lists/tuples/deques/heaps, min/max/sorted (they only compare). Anything that
# needs a concrete value (hashing into a set/dict, indexing with a value, //, %,
# str(), float) stops the proof as "unsupported" instead of guessing.

z3 = None  # imported on first use: z3-solver is only needed for --prove


def require_z3():
    global z3
    if z3 is None:
        try:
            import z3 as _z3
        except ImportError:
            print("acl: --prove needs Z3: pip install z3-solver", file=sys.stderr)
            raise SystemExit(2)
        z3 = _z3
    return z3


class SymbolicUnsupported(BaseException):
    """The program needs a concrete value. BaseException so that a target's
    own `except Exception` cannot swallow it."""


class ProofTimeout(BaseException):
    pass


class _PathContext:
    """One execution: replays a decision prefix, then explores new branches."""

    def __init__(self, prefix, assumptions, deadline):
        self.prefix = prefix
        self.decisions: list[bool] = []
        self.pending: list[list[bool]] = []
        self.deadline = deadline
        self.solver = z3.Solver()
        self.solver.add(*assumptions)

    def branch(self, cond) -> bool:
        if time.perf_counter() > self.deadline:
            raise ProofTimeout()
        k = len(self.decisions)
        if k < len(self.prefix):
            take = self.prefix[k]
        else:
            feasible = {}
            for side in (True, False):
                self.solver.push()
                self.solver.add(cond if side else z3.Not(cond))
                feasible[side] = self.solver.check() == z3.sat
                self.solver.pop()
            if feasible[True] and feasible[False]:
                self.pending.append(self.decisions + [False])
                take = True
            else:
                take = feasible[True]
        self.decisions.append(take)
        self.solver.add(cond if take else z3.Not(cond))
        return take


_PATH: _PathContext | None = None


def _lift(v):
    if isinstance(v, SymInt):
        return v.e
    if isinstance(v, bool):
        return z3.IntVal(int(v))
    if isinstance(v, int):
        return z3.IntVal(v)
    raise SymbolicUnsupported(f"mixing a symbolic int with {type(v).__name__}")


class SymBool:
    def __init__(self, e):
        self.e = e

    def __bool__(self):
        return _PATH.branch(self.e)


def _unsupported(what):
    def method(self, *_args):
        raise SymbolicUnsupported(what)

    return method


class SymInt:
    """An int whose value is a Z3 term. Arithmetic stays symbolic; using it as a
    condition forks the path."""

    __slots__ = ("e",)

    def __init__(self, e):
        self.e = e

    def _arith(self, other, op):
        if not isinstance(other, (SymInt, int)):
            if isinstance(other, float):
                raise SymbolicUnsupported("int/float arithmetic")
            return NotImplemented
        return SymInt(op(self.e, _lift(other)))

    def _cmp(self, other, op):
        if isinstance(other, float):
            if math.isinf(other):
                # every integer is below +inf and above -inf: no branch needed
                return op(0, 1 if other > 0 else -1)
            if other.is_integer():
                return SymBool(op(self.e, z3.IntVal(int(other))))
            raise SymbolicUnsupported("comparing a symbolic int with a non-integral float")
        if not isinstance(other, (SymInt, int)):
            return NotImplemented
        return SymBool(op(self.e, _lift(other)))

    __add__ = lambda s, o: s._arith(o, lambda a, b: a + b)
    __radd__ = lambda s, o: s._arith(o, lambda a, b: b + a)
    __sub__ = lambda s, o: s._arith(o, lambda a, b: a - b)
    __rsub__ = lambda s, o: s._arith(o, lambda a, b: b - a)
    __mul__ = lambda s, o: s._arith(o, lambda a, b: a * b)
    __rmul__ = lambda s, o: s._arith(o, lambda a, b: b * a)
    __neg__ = lambda s: SymInt(-s.e)
    __pos__ = lambda s: s
    __abs__ = lambda s: SymInt(z3.If(s.e >= 0, s.e, -s.e))
    __lt__ = lambda s, o: s._cmp(o, lambda a, b: a < b)
    __le__ = lambda s, o: s._cmp(o, lambda a, b: a <= b)
    __gt__ = lambda s, o: s._cmp(o, lambda a, b: a > b)
    __ge__ = lambda s, o: s._cmp(o, lambda a, b: a >= b)

    def __eq__(self, other):
        if isinstance(other, float) and other.is_integer():
            other = int(other)
        if isinstance(other, (SymInt, int)):
            return SymBool(self.e == _lift(other))
        if isinstance(other, float):
            if math.isinf(other) or math.isnan(other):
                return False
            raise SymbolicUnsupported("comparing a symbolic int with a non-integral float")
        return False

    def __ne__(self, other):
        result = self.__eq__(other)
        return SymBool(z3.Not(result.e)) if isinstance(result, SymBool) else not result

    def __bool__(self):
        return _PATH.branch(self.e != 0)

    def __repr__(self):
        return f"SymInt({self.e})"

    __hash__ = _unsupported("hashing a symbolic value (set/dict key)")
    __index__ = _unsupported("using a symbolic value as an index or length")
    __int__ = _unsupported("int() of a symbolic value")
    __float__ = _unsupported("float() of a symbolic value")
    __str__ = _unsupported("str() of a symbolic value")
    __format__ = _unsupported("formatting a symbolic value")
    __round__ = _unsupported("round() of a symbolic value")


for _name in (
    "floordiv",
    "rfloordiv",
    "mod",
    "rmod",
    "truediv",
    "rtruediv",
    "pow",
    "rpow",
    "lshift",
    "rlshift",
    "rshift",
    "rrshift",
    "and",
    "rand",
    "or",
    "ror",
    "xor",
    "rxor",
    "divmod",
    "rdivmod",
    "invert",
):
    setattr(SymInt, f"__{_name}__", _unsupported(f"operator {_name} on a symbolic int"))
del _name


def _differ(x, y):
    """Z3 formula: x and y are observably different results."""
    if (
        isinstance(x, (SymInt, int))
        and isinstance(y, (SymInt, int))
        and not (isinstance(x, bool) ^ isinstance(y, bool))
    ):
        return _lift(x) != _lift(y)
    if isinstance(x, (list, tuple, deque)) and isinstance(y, (list, tuple, deque)):
        if type(x) is not type(y) or len(x) != len(y):
            return z3.BoolVal(True)
        return z3.Or([_differ(a, b) for a, b in zip(x, y)]) if len(x) else z3.BoolVal(False)
    if isinstance(x, (SymInt,)) or isinstance(y, (SymInt,)):
        return z3.BoolVal(True)  # symbolic int vs None/str/...
    try:
        return z3.BoolVal(bool(x != y))
    except Exception:  # noqa: BLE001
        return z3.BoolVal(True)


def _observe(fn, args):
    try:
        return ("ok", fn(*args))
    except (SymbolicUnsupported, ProofTimeout):
        raise
    except RecursionError:
        raise SymbolicUnsupported("recursion too deep under symbolic execution")
    except Exception as exc:  # noqa: BLE001 - exceptions are behaviour
        return ("raise", type(exc).__name__)


def _behaviours_differ(r1, r2):
    if r1[0] != r2[0]:
        return z3.BoolVal(True)
    if r1[0] == "raise":
        return z3.BoolVal(r1[1] != r2[1])
    return _differ(r1[1], r2[1])


class _Alarm:
    """Wall-clock guard for loops that never branch on a symbolic value."""

    def __init__(self, deadline):
        self.deadline = deadline
        self.old = None

    def __enter__(self):
        import signal

        if hasattr(signal, "setitimer") and threading_main_thread():

            def handler(_sig, _frame):
                raise ProofTimeout()

            self.old = signal.signal(signal.SIGALRM, handler)
            signal.setitimer(signal.ITIMER_REAL, max(0.01, self.deadline - time.perf_counter()))
        return self

    def __exit__(self, *_exc):
        import signal

        if self.old is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, self.old)
        return False


def threading_main_thread() -> bool:
    import threading

    return threading.current_thread() is threading.main_thread()


@dataclass
class Proof:
    status: str  # proved | partial | counterexample | unsupported | timeout
    max_n: int
    proved_up_to: int = -1  # largest length fully proved
    paths: int = 0
    seconds: float = 0.0
    counterexample: list | None = None
    outputs: tuple | None = None  # behaviour of each function on the counterexample
    reason: str = ""

    def summary(self) -> str:
        cost = f"[{self.paths} paths, {self.seconds:.1f}s]"
        upto = (
            f"every integer list of length <= {self.proved_up_to}"
            if self.proved_up_to >= 0
            else "no length"
        )
        if self.status == "proved":
            return f"EQUIVALENT for {upto} {cost}"
        if self.status == "partial":
            return f"EQUIVALENT for {upto}; stopped before {self.max_n} ({self.reason}) {cost}"
        if self.status == "counterexample":
            shown = ", ".join(repr(a) for a in self.counterexample)
            a, b = self.outputs
            return f"COUNTEREXAMPLE f({shown}): {_show_behaviour(a)} vs {_show_behaviour(b)} {cost}"
        if self.status == "unsupported":
            return (
                f"not provable here: {self.reason}"
                + (f" (EQUIVALENT for {upto} before that)" if self.proved_up_to >= 1 else "")
                + f" {cost}"
            )
        return f"timed out before proving any length {cost}"

    def as_dict(self) -> dict:
        return dict(
            status=self.status,
            max_n=self.max_n,
            proved_up_to=self.proved_up_to,
            paths=self.paths,
            seconds=round(self.seconds, 2),
            counterexample=self.counterexample,
            outputs=[_show_behaviour(o) for o in self.outputs] if self.outputs else None,
            reason=self.reason,
            summary=self.summary(),
        )


def _show_behaviour(b) -> str:
    return repr(b[1]) if b[0] == "ok" else f"raises {b[1]}"


def prove_equivalent(
    f: Callable, g: Callable, domain: ProofDomain, max_n: int, timeout: float = 60.0
) -> Proof:
    """Prove f and g behave identically (same result, or same exception type) on
    every list of integers of length <= max_n (and every k in 1..n+1 when the
    domain has a window argument), or return the smallest counterexample."""
    global _PATH
    require_z3()
    start = time.perf_counter()
    deadline = start + timeout
    proof = Proof("proved", max_n)
    try:
        with _Alarm(deadline):
            for n in range(max_n + 1):
                xs = [SymInt(z3.Int(f"a{i}")) for i in range(n)]
                assumptions = [x.e >= 0 for x in xs] if domain.nonneg else []
                for k in range(1, n + 2) if domain.with_k else (None,):

                    def args():
                        return (list(xs),) if k is None else (list(xs), k)

                    todo = [[]]
                    while todo:
                        _PATH = _PathContext(todo.pop(), assumptions, deadline)
                        r1 = _observe(f, args())
                        r2 = _observe(g, args())
                        todo.extend(_PATH.pending)
                        proof.paths += 1
                        _PATH.solver.add(_behaviours_differ(r1, r2))
                        if _PATH.solver.check() == z3.sat:
                            model = _PATH.solver.model()
                            values = [model.eval(x.e, model_completion=True).as_long() for x in xs]
                            cex = [values] + ([k] if k is not None else [])
                            _PATH = None
                            proof.status = "counterexample"
                            proof.counterexample = cex
                            proof.outputs = (run_safe(f, tuple(cex)), run_safe(g, tuple(cex)))
                            return proof
                proof.proved_up_to = n
    except SymbolicUnsupported as exc:
        proof.status, proof.reason = "unsupported", str(exc)
    except ProofTimeout:
        proof.status = "partial" if proof.proved_up_to >= 0 else "timeout"
        proof.reason = f"time limit {timeout:g}s"
    finally:
        _PATH = None
        proof.seconds = time.perf_counter() - start
    return proof


def domain_for(spec_name: str | None, fn: Callable, nonneg: bool = False) -> ProofDomain:
    if spec_name:
        return SPECS[spec_name].proof_domain
    return ProofDomain(with_k=required_arity(fn) == 2, nonneg=nonneg)


def run_prove(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        prog="quadfix prove",
        description="Prove two functions of a Python file equivalent on every "
        "integer list up to a length bound (Z3), or find the "
        "smallest counterexample. A second parameter is treated as "
        "a window size k and enumerated over 1..n+1.",
    )
    parser.add_argument("file", help="Python file (its top-level code is executed)")
    parser.add_argument("first", help="module-level function name")
    parser.add_argument("second", help="module-level function name")
    parser.add_argument(
        "-n",
        "--max-len",
        type=int,
        default=5,
        help="prove for every list length up to this (default 5)",
    )
    parser.add_argument("--nonneg", action="store_true", help="restrict list values to >= 0")
    parser.add_argument("--timeout", type=float, default=60.0, help="seconds")
    parser.add_argument("--json", action="store_true")
    opts = parser.parse_args(argv)
    require_z3()
    try:
        with open(opts.file, encoding="utf-8") as fh:
            src = fh.read()
    except OSError as exc:
        print(f"acl: cannot read {opts.file}: {exc}", file=sys.stderr)
        return 2
    namespace = load_target(opts.file, src)
    fns = []
    for name in (opts.first, opts.second):
        fn = namespace.get(name)
        if not inspect.isfunction(fn):
            print(f"acl: {name} is not a module-level function in {opts.file}", file=sys.stderr)
            return 2
        fns.append(fn)
    arities = [required_arity(f) for f in fns]
    if arities[0] != arities[1] or arities[0] not in (1, 2):
        print(
            f"acl: both functions must take (list) or (list, k) as required "
            f"parameters; found {arities[0]} and {arities[1]}",
            file=sys.stderr,
        )
        return 2
    proof = prove_equivalent(
        fns[0], fns[1], domain_for(None, fns[0], opts.nonneg), opts.max_len, opts.timeout
    )
    if opts.json:
        import json

        print(json.dumps(proof.as_dict(), indent=2))
    else:
        print(f"{opts.first} vs {opts.second}: {proof.summary()}")
    return {"proved": 0, "counterexample": 1}.get(proof.status, 3)


# ============================================================================
# Main experiment
# ============================================================================


def holes_str(holes: dict) -> str:
    return ", ".join(f"{k}={v}" for k, v in holes.items())


def run_demo(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        prog="quadfix demo", description="Run the built-in laboratory experiment."
    )
    parser.add_argument("--quick", action="store_true", help="smaller run")
    parser.add_argument(
        "--mutants", type=int, default=None, help="mutants per program (default 12, quick 5)"
    )
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument(
        "--show-source", action="store_true", help="print every synthesized solution in full"
    )
    args = parser.parse_args(argv)
    sizes = [32, 64, 128] if args.quick else [50, 100, 200, 400]
    n_mutants = args.mutants if args.mutants is not None else (5 if args.quick else 12)
    rng = random.Random(args.seed)

    # ------------------------------------------------------------------ 1
    section("1. SAIR - specifications (oracles written from the definitions)")
    rows = []
    for spec in SPECS.values():
        ex, rd = spec.cases()
        rows.append([spec.name, spec.arity, len(ex), len(rd), spec.description])
    table(["spec", "arity", "exhaustive", "random", "definition"], rows)

    # ------------------------------------------------------------------ 2
    section("2. Library verified against the oracles")
    library = [Impl(name, spec, decoy, src) for name, spec, decoy, src in LIBRARY_SOURCES]
    rows = []
    for impl in library:
        cex, checked = SPECS[impl.spec].verify(impl.fn)
        verdict = f"PASS ({checked} inputs)" if cex is None else f"FAIL: {cex}"
        rows.append([impl.name, impl.spec, "decoy" if impl.decoy else "", verdict])
        if impl.decoy:
            check(cex is not None, f"decoy {impl.name} should fail its spec")
        else:
            check(cex is None, f"{impl.name} should pass its spec")
    table(["implementation", "spec", "", "result"], rows)

    # The original rewrite's two separate failure modes, shown explicitly.
    decoy = next(i for i in library if i.name == "dup_set_decoy").fn
    guarded = next(i for i in library if i.name == "dup_guarded").fn
    print("\n  len(set(a)) != len(a) vs the pairwise definition:")
    for case in ([NAN, NAN], [[0], [1]], [1, True]):
        print(
            f"    {case!r:16} definition={oracle_duplicate(case)!r:5} "
            f"set-rewrite={run_safe(decoy, (case,))[1]!r:11} "
            f"guarded={run_safe(guarded, (case,))[1]!r}"
        )

    # ------------------------------------------------------------------ 3
    section("3. AIR - static structure and bounds (tree-sitter)")
    from importlib.metadata import version

    print(
        f"  parser: tree-sitter {version('tree-sitter')}, "
        f"tree-sitter-python {version('tree-sitter-python')}"
    )
    for impl in library:
        check(
            render(impl.src.encode(), ts_parse(impl.src).root_node, {}, lambda _n: False)
            == impl.src,
            f"identity rewrite must reproduce {impl.name} byte for byte",
        )
    airs = {impl.name: extract_air(impl.src) for impl in library}
    rows = []
    for impl in library:
        air = airs[impl.name]
        rows.append(
            [
                impl.name,
                air.naive_bound,
                air.bound,
                len([l for l in air.loops if l["amortized"]]),
                normalized_hash(impl.src),
            ]
        )
    table(
        [
            "implementation",
            "nested-loop bound",
            "amortized bound",
            "amortized loops",
            "normalized tree",
        ],
        rows,
    )
    print("\n  Amortization evidence:")
    for impl in library:
        for reason in airs[impl.name].evidence:
            print(f"    {impl.name}: {reason}")
    print("\n  Caveats the extractor attaches:")
    for impl in library:
        if airs[impl.name].uncertainties:
            print(f"    {impl.name}: {'; '.join(airs[impl.name].uncertainties)}")
    check(airs["nearest_scan"].bound == "O(n^2)", "nearest_scan should stay O(n^2)")
    check(airs["nearest_stack"].bound == "O(n)", "nearest_stack should be O(n)")
    check(airs["window_deque"].bound == "O(n)", "window_deque should be O(n)")
    check(airs["window_heap"].bound == "O(n log n)", "window_heap should be O(n log n)")
    check(airs["window_scan"].bound == "O(n*k)", "window_scan should be O(n*k)")
    check(airs["hist_stack"].bound == "O(n)", "hist_stack should be O(n)")

    # ------------------------------------------------------------------ 4
    section(f"4. Cost growth - executed lines, worst of 5 input shapes, n = {sizes}")
    growth: dict[str, Growth] = {}
    rows = []
    for impl in library:
        g = measure_growth(impl.fn, SPECS[impl.spec], sizes)
        growth[impl.name] = g
        rows.append(
            [
                impl.name,
                " ".join(str(c) for c in g.costs),
                f"{g.slope:.2f}",
                g.label,
                airs[impl.name].bound,
            ]
        )
    table(["implementation", "line counts", "slope", "measured", "static"], rows)
    print(
        "  (window inputs use k = n/4, so O(n*k) appears as ~n^2; heapq and other "
        "C builtins count as one line)"
    )
    for name in ("nearest_scan", "window_scan", "hist_intervals", "dup_pairs"):
        check(growth[name].label == "~n^2", f"{name} should measure ~n^2")
    for name in ("nearest_stack", "window_deque", "hist_stack", "dup_guarded"):
        check(growth[name].label == "~n", f"{name} should measure ~n")

    # ------------------------------------------------------------------ 5
    section("5. CEGIS - synthesis from the specification over two sketches")
    space = sum(1 for s in SKETCHES for _ in s.space())
    print(f"  Sketches: {', '.join(s.name for s in SKETCHES)}  ({space} candidates per spec)")
    synthesized: dict[str, Impl] = {}
    synth_growth: dict[str, Growth] = {}
    for spec in SPECS.values():
        result = cegis(spec, SKETCHES)
        print(f"\n  -- {spec.name}")
        for key in (
            "candidates",
            "pruned by type (arity)",
            "pruned by known counterexamples",
            "verifier calls",
            "counterexamples learned",
            "solutions",
        ):
            print(f"     {key:34} {result.stats[key]}")
        print("     counterexamples, in the order they were learned:")
        for sketch, holes, cex in result.trace[:8]:
            print(f"       [{sketch}: {holes_str(holes)}]")
            print(f"         {cex}")
        if len(result.trace) > 8:
            print(f"       ... {len(result.trace) - 8} more")
        if not result.solutions:
            print("     NO SOLUTION in these sketches (the grammar cannot express it).")
            continue
        print("     solutions (all verified):")
        for sol in result.solutions:
            print(f"       [{sol.sketch}: {holes_str(sol.holes)}]  ({sol.checked} inputs)")
        best = result.solutions[0]
        impl = Impl(
            f"synth_{spec.name}",
            spec.name,
            False,
            best.src,
            origin=f"synth_{spec.name}",
            fn=best.fn,
        )
        synthesized[spec.name] = impl
        air = extract_air(best.src)
        g = measure_growth(best.fn, spec, sizes)
        synth_growth[spec.name] = g
        print(
            f"     chosen: {holes_str(best.holes)} -> static {air.bound}, measured "
            f"{g.label} (slope {g.slope:.2f})"
        )
        if args.show_source or spec.name == "nearest":
            print("     source:")
            for line in best.src.rstrip().splitlines():
                print("       | " + line)
    check(
        set(synthesized) == {"nearest", "window", "histogram"},
        "CEGIS should solve nearest, window, histogram and nothing else",
    )

    # ------------------------------------------------------------------ 6
    section(f"6. Semantic convergence under mutation ({n_mutants} mutants per program)")
    pool: list[Impl] = list(library) + list(synthesized.values())
    mutants: list[Impl] = []
    for base in pool:
        base_sig = behaviour_signature(base.fn)
        for m in range(n_mutants):
            src = mutate(base.src, rng)
            mutant = Impl(f"{base.name}~{m}", base.spec, base.decoy, src, origin=base.name)
            check(
                behaviour_signature(mutant.fn) == base_sig,
                f"mutation changed behaviour of {base.name}: {src}",
            )
            mutants.append(mutant)
    everything = pool + mutants
    sig = {p.name: behaviour_signature(p.fn) for p in everything}
    levels = [
        ("programs", len(everything)),
        ("distinct raw trees", len({raw_hash(p.src) for p in everything})),
        ("distinct normalized trees", len({normalized_hash(p.src) for p in everything})),
        ("distinct behaviours on the probe set", len(set(sig.values()))),
    ]
    table(["level", "count"], [[k, v] for k, v in levels])
    norm = {p.name: normalized_hash(p.src) for p in everything}
    check(
        all(norm[m.name] == norm[m.origin] for m in mutants),
        "normalization should undo every mutation",
    )
    by_norm = defaultdict(list)
    for p in pool:
        by_norm[norm[p.name]].append(p.name)
    for names in by_norm.values():
        if len(names) > 1:
            print(f"  Same program up to renaming/orientation: {' == '.join(names)}")

    print("\n  Behaviour groups (formed without looking at the specs), then checked against them:")
    groups: dict[str, list[Impl]] = defaultdict(list)
    for p in everything:
        groups[sig[p.name]].append(p)
    all_growth = dict(growth)
    all_growth.update({f"synth_{k}": v for k, v in synth_growth.items()})
    rows = []
    for s, members in sorted(groups.items(), key=lambda kv: kv[1][0].spec):
        origins = sorted({m.origin for m in members})
        verified, split = [], []
        for origin in origins:
            rep = next(m for m in members if m.origin == origin)
            cex, _ = SPECS[rep.spec].verify(rep.fn)
            (verified if cex is None else split).append((origin, cex))
        classes = sorted({all_growth[o].label for o in origins if o in all_growth})
        rows.append(
            [
                s,
                members[0].spec,
                len(members),
                ", ".join(o for o, _ in verified) or "-",
                ", ".join(o for o, _ in split) or "-",
                " / ".join(classes),
            ]
        )
        for origin, cex in split:
            if verified:
                print(
                    f"    probe group {s} MERGED {origin} with "
                    f"{', '.join(o for o, _ in verified)}; the spec splits it: {cex}"
                )
    table(["probe sig", "spec", "size", "verified members", "split off", "growth classes"], rows)

    # ------------------------------------------------------------------ 7
    section("7. Optimization report")
    static = {name: air.bound for name, air in airs.items()}
    static.update({s.name: extract_air(s.src).bound for s in synthesized.values()})
    rows = []
    for impl in library:
        if impl.decoy or all_growth[impl.name].label == "~n":
            continue
        group = groups[sig[impl.name]]
        candidates = sorted(
            {m.origin for m in group if not m.decoy and m.origin != impl.name},
            key=lambda o: (bound_rank(static[o]), all_growth[o].slope),
        )
        best_lib = next((o for o in candidates if not o.startswith("synth_")), "-")
        synth = synthesized.get(impl.spec)
        rows.append(
            [
                impl.name,
                f"{all_growth[impl.name].label} ({all_growth[impl.name].slope:.2f})",
                f"{best_lib} ({all_growth[best_lib].slope:.2f})" if best_lib != "-" else "-",
                f"{synth.name} ({synth_growth[impl.spec].slope:.2f})"
                if synth
                else "none in grammar",
            ]
        )
    table(
        ["quadratic implementation", "measured", "library replacement", "synthesized replacement"],
        rows,
    )

    # ------------------------------------------------------------------ 8
    section("8. What has and has not been established")
    print("""  Established for each accepted replacement:
    - output equality with an independent oracle on every input of a bounded
      exhaustive domain plus seeded random inputs (counts shown above);
    - a static bound from a sufficient amortization rule, matched by the measured
      line-count growth on five adversarial input shapes.
  Not established:
    - equivalence for all inputs (that needs a proof or an SMT/symbolic check;
      the frontier invariants are the standard textbook arguments);
    - the specs and the sketches are written by hand: CEGIS fills holes in two
      skeletons and finds every correct filling; it does not invent skeletons
      (duplicate detection has no solution in this grammar);
    - dup_guarded holds only if hash agrees with ==, == is reflexive for
      non-NaN values and == has no side effects.""")

    section("Result")
    if FAILURES:
        print(f"  {len(FAILURES)} self-check(s) FAILED:")
        for f in FAILURES:
            print("   - " + f)
        return 1
    print("  All self-checks passed.")
    return 0


USAGE = """usage:
  quadfix analyze FILE [--run] [--rewrite OUT] [--prove [N]] [-f NAME] [--json] ...
  quadfix FILE ...            (shorthand for analyze)
  quadfix prove FILE F G [-n N] [--nonneg]   (Z3 bounded equivalence proof)
  quadfix demo [--quick] [--mutants N] [--seed S] [--show-source]
  quadfix                     (same as demo)
Run `quadfix analyze -h` or `quadfix demo -h` for all options."""


def main(argv: list[str] | None = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] in ("-h", "--help", "help"):
        print(__doc__)
        print(USAGE)
        return 0
    if not argv or argv[0] == "demo":
        return run_demo(argv[1:])
    if argv[0] == "analyze":
        return run_analyze(argv[1:])
    if argv[0] == "prove":
        return run_prove(argv[1:])
    if argv[0] == "-" or argv[0].endswith(".py") or not argv[0].startswith("-"):
        return run_analyze(argv)
    return run_demo(argv)


if __name__ == "__main__":
    sys.exit(main())
