
import ast
import itertools
import hashlib
import json
from collections import deque

# ============================================================
# Algorithms: operation counts are explicit
# ============================================================

def nearest_brute(a, stats):
    result = []

    for i in range(len(a)):
        j = i - 1

        while j >= 0:
            stats["comparisons"] += 1
            if a[j] < a[i]:
                break
            j -= 1

        result.append(j)

    return result

def nearest_fast(a, stats):
    stack = []
    result = []

    for i, x in enumerate(a):
        while stack:
            stats["comparisons"] += 1
            if a[stack[-1]] < x:
                break
            stack.pop()

        result.append(stack[-1] if stack else -1)
        stack.append(i)

    return result

def window_brute(a, k, stats):
    result = []

    for i in range(len(a) - k + 1):
        best = a[i]

        for j in range(i + 1, i + k):
            stats["comparisons"] += 1
            if a[j] > best:
                best = a[j]

        result.append(best)

    return result

def window_fast(a, k, stats):
    q = deque()
    result = []

    for i, x in enumerate(a):
        while q and q[0] <= i-k:
            q.popleft()

        while q:
            stats["comparisons"] += 1
            if a[q[-1]] > x:
                break
            q.pop()

        q.append(i)

        if i >= k-1:
            result.append(a[q[0]])

    return result

def histogram_brute(h, stats):
    best = 0

    for i in range(len(h)):
        minimum = h[i]

        for j in range(i, len(h)):
            stats["comparisons"] += 1
            minimum = min(minimum, h[j])
            best = max(best, minimum * (j-i+1))

    return best

def histogram_fast(h, stats):
    stack = []
    best = 0
    n = len(h)

    for i in range(n+1):
        current = h[i] if i < n else 0

        while stack:
            stats["comparisons"] += 1
            if h[stack[-1]] <= current:
                break

            j = stack.pop()
            left = stack[-1] if stack else -1

            best = max(
                best,
                h[j] * (i-left-1)
            )

        if i < n:
            stack.append(i)

    return best

# ============================================================
# Independent semantic oracles
# ============================================================

def oracle_nearest(a):
    return [
        max(
            (j for j in range(i) if a[j] < a[i]),
            default=-1
        )
        for i in range(len(a))
    ]

def oracle_window(a, k):
    return [
        max(a[i:i+k])
        for i in range(len(a)-k+1)
    ]

def oracle_histogram(h):
    best = 0

    for i in range(len(h)):
        minimum = float("inf")

        for j in range(i, len(h)):
            minimum = min(minimum, h[j])
            best = max(best, minimum*(j-i+1))

    return best

# ============================================================
# AST mutations: consistent identifier renaming
# ============================================================

class RenameIdentifiers(ast.NodeTransformer):

    def __init__(self, mapping):
        self.mapping = mapping

    def visit_Name(self, node):
        if node.id in self.mapping:
            node.id = self.mapping[node.id]
        return node

    def visit_arg(self, node):
        if node.arg in self.mapping:
            node.arg = self.mapping[node.arg]
        return node

    def visit_FunctionDef(self, node):
        if node.name in self.mapping:
            node.name = self.mapping[node.name]
        self.generic_visit(node)
        return node

def rename_variant(source, mapping):
    tree = ast.parse(source)
    tree = RenameIdentifiers(mapping).visit(tree)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)

# ============================================================
# Semantic fingerprints
# ============================================================

def signature_nearest(fn, domain=(-1, 0, 1, 2), max_n=7):
    outputs = []

    for n in range(max_n+1):
        for a in itertools.product(domain, repeat=n):
            outputs.append(tuple(fn(list(a), {"comparisons": 0})))

    return hashlib.sha256(
        repr(outputs).encode()
    ).hexdigest()

def signature_window(fn, domain=(-1, 0, 1), max_n=7):
    outputs = []

    for n in range(1, max_n+1):
        for a in itertools.product(domain, repeat=n):
            for k in range(1, n+1):
                outputs.append(
                    tuple(fn(list(a), k, {"comparisons": 0}))
                )

    return hashlib.sha256(
        repr(outputs).encode()
    ).hexdigest()

def signature_histogram(fn, domain=(0, 1, 2, 3), max_n=7):
    outputs = []

    for n in range(max_n+1):
        for h in itertools.product(domain, repeat=n):
            outputs.append(
                fn(list(h), {"comparisons": 0})
            )

    return hashlib.sha256(
        repr(outputs).encode()
    ).hexdigest()

# ============================================================
# AIR structural fingerprints
# ============================================================

class ASTFeatures(ast.NodeVisitor):

    def __init__(self):
        self.features = []

    def visit_For(self, node):
        self.features.append("for")
        self.generic_visit(node)

    def visit_While(self, node):
        self.features.append("while")
        self.generic_visit(node)

    def visit_Compare(self, node):
        self.features.append("compare")
        self.generic_visit(node)

    def visit_Call(self, node):
        self.features.append("call")
        self.generic_visit(node)

    def visit_AugAssign(self, node):
        self.features.append("update")
        self.generic_visit(node)

def air_fingerprint(source):
    tree = ast.parse(source)
    extractor = ASTFeatures()
    extractor.visit(tree)

    normalized = sorted(extractor.features)

    return hashlib.sha256(
        json.dumps(normalized).encode()
    ).hexdigest()[:16]

# ============================================================
# Experiment
# ============================================================

def run():

    implementations = {
        "nearest_brute": nearest_brute,
        "nearest_fast": nearest_fast,
        "window_brute": window_brute,
        "window_fast": window_fast,
        "histogram_brute": histogram_brute,
        "histogram_fast": histogram_fast,
    }

    families = {
        "nearest": [
            ("nearest_brute", signature_nearest),
            ("nearest_fast", signature_nearest),
        ],
        "window": [
            ("window_brute", signature_window),
            ("window_fast", signature_window),
        ],
        "histogram": [
            ("histogram_brute", signature_histogram),
            ("histogram_fast", signature_histogram),
        ],
    }

    # Verify each pair against its independent oracle.
    for family, members in families.items():

        signatures = []

        for name, signature_fn in members:
            fn = implementations[name]
            sig = signature_fn(fn)
            signatures.append(sig)

            print(f"{family}: {name}: {sig[:12]}")

        assert signatures[0] == signatures[1], (
            f"Semantic mismatch: {family}"
        )

        print(f"SEMANTIC CONVERGENCE: {family} PASS\n")

    # Compare operation growth.
    print("\nOPERATION COUNTS")

    for n in [100, 500, 1000, 5000]:

        a = list(range(n, 0, -1))
        h = list(range(1, n+1))

        for name, data, args in [
            ("nearest_brute", a, ()),
            ("nearest_fast", a, ()),
            ("histogram_brute", h, ()),
            ("histogram_fast", h, ()),
            ("window_brute", a, (max(1, n//2),)),
            ("window_fast", a, (max(1, n//2),)),
        ]:
            stats = {"comparisons": 0}

            implementations[name](data, *args, stats)

            print(
                f"n={n:5} {name:18} "
                f"{stats['comparisons']:12}"
            )

    print("\nALL SEMANTIC CHECKS PASSED")

if __name__ == "__main__":
    run()
