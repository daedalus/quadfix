
import ast
from dataclasses import dataclass, field

# ==========================================================
# Structural representation
# ==========================================================

@dataclass
class Features:
    loops: int = 0
    nested_loops: int = 0
    while_loops: int = 0
    comparisons: int = 0
    subscripts: int = 0
    multiplications: int = 0
    additions: int = 0
    append_calls: int = 0
    pop_calls: int = 0
    min_calls: int = 0
    max_calls: int = 0
    decrement: int = 0
    range_calls: int = 0
    indexed_comparisons: int = 0
    evidence: list = field(default_factory=list)

class FeatureExtractor(ast.NodeVisitor):

    def __init__(self):
        self.f = Features()
        self.loop_depth = 0

    def visit_For(self, node):
        self.f.loops += 1
        if self.loop_depth:
            self.f.nested_loops += 1

        self.loop_depth += 1
        for child in node.body:
            self.visit(child)
        self.loop_depth -= 1

        for child in node.orelse:
            self.visit(child)

    def visit_While(self, node):
        self.f.while_loops += 1
        if self.loop_depth:
            self.f.nested_loops += 1

        self.loop_depth += 1
        for child in node.body:
            self.visit(child)
        self.loop_depth -= 1

        self.visit(node.test)

    def visit_Compare(self, node):
        self.f.comparisons += 1

        if (
            isinstance(node.left, ast.Subscript)
            and any(isinstance(x, ast.Subscript)
                    for x in node.comparators)
        ):
            self.f.indexed_comparisons += 1
            self.f.evidence.append("Indexed-element comparison")

        self.generic_visit(node)

    def visit_Subscript(self, node):
        self.f.subscripts += 1
        self.generic_visit(node)

    def visit_BinOp(self, node):
        if isinstance(node.op, ast.Mult):
            self.f.multiplications += 1
        elif isinstance(node.op, ast.Add):
            self.f.additions += 1

        self.generic_visit(node)

    def visit_AugAssign(self, node):
        if isinstance(node.op, ast.Sub):
            self.f.decrement += 1
            self.f.evidence.append("Decrementing loop state")

        self.generic_visit(node)

    def visit_Call(self, node):
        if isinstance(node.func, ast.Attribute):
            name = node.func.attr
            if name == "append":
                self.f.append_calls += 1
            elif name == "pop":
                self.f.pop_calls += 1

        elif isinstance(node.func, ast.Name):
            name = node.func.id

            if name == "min":
                self.f.min_calls += 1
            elif name == "max":
                self.f.max_calls += 1
            elif name == "range":
                self.f.range_calls += 1

        self.generic_visit(node)

# ==========================================================
# Discovery hypotheses
# ==========================================================

@dataclass
class Discovery:
    name: str
    score: int
    complexity: str
    candidate: str
    evidence: list

def discover(fn):

    extractor = FeatureExtractor()
    extractor.visit(fn)

    f = extractor.f
    results = []

    # Nearest smaller element
    score = 0
    evidence = []

    if f.while_loops:
        score += 3
        evidence.append("Backward/repeated search loop")

    if f.indexed_comparisons:
        score += 3
        evidence.append("Indexed value comparison")

    if f.decrement:
        score += 2
        evidence.append("Decreasing index")

    if f.append_calls:
        score += 1
        evidence.append("Result accumulation")

    if score >= 6:
        results.append(Discovery(
            "Nearest smaller element",
            score,
            "O(n^2) -> O(n)",
            "Monotonic increasing stack",
            evidence
        ))

    # Sliding window maximum
    score = 0
    evidence = []

    if f.nested_loops:
        score += 2
        evidence.append("Nested iteration")

    if f.indexed_comparisons:
        score += 2
        evidence.append("Indexed-element comparison")

    if f.max_calls or f.comparisons:
        score += 2
        evidence.append("Maximum selection")

    if f.append_calls:
        score += 1
        evidence.append("Window result accumulation")

    if score >= 5:
        results.append(Discovery(
            "Sliding-window maximum",
            score,
            "O(nk) -> O(n)",
            "Monotonic deque",
            evidence
        ))

    # Largest rectangle in histogram
    score = 0
    evidence = []

    if f.nested_loops:
        score += 2
        evidence.append("Nested interval enumeration")

    if f.subscripts:
        score += 1
        evidence.append("Indexed height access")

    if f.multiplications:
        score += 2
        evidence.append("Height multiplied by width")

    if f.min_calls:
        score += 2
        evidence.append("Running minimum")

    if f.max_calls:
        score += 1
        evidence.append("Maximum area accumulation")

    if score >= 5:
        results.append(Discovery(
            "Largest rectangle in histogram",
            score,
            "O(n^2) -> O(n)",
            "Monotonic stack",
            evidence
        ))

    return f, sorted(
        results,
        key=lambda x: x.score,
        reverse=True
    )

# ==========================================================
# Source-level analysis
# ==========================================================

def analyze(source):

    tree = ast.parse(source)
    report = {}

    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            features, discoveries = discover(node)

            report[node.name] = {
                "features": features,
                "discoveries": discoveries
            }

    return report

def print_report(report):

    for name, item in report.items():

        f = item["features"]

        print("\nFUNCTION:", name)
        print("Loops:", f.loops)
        print("Nested loops:", f.nested_loops)
        print("While loops:", f.while_loops)
        print("Indexed comparisons:", f.indexed_comparisons)
        print("Multiplications:", f.multiplications)
        print("Min calls:", f.min_calls)
        print("Max calls:", f.max_calls)

        print("\nDISCOVERIES:")

        if not item["discoveries"]:
            print("No recognized pattern")
            continue

        for d in item["discoveries"]:
            print(
                d.name,
                "| confidence score:", d.score,
                "|", d.complexity,
                "| candidate:", d.candidate
            )

            for e in d.evidence:
                print("  -", e)

# ==========================================================
# Test inputs
# ==========================================================

examples = {

"nearest_smaller": """
def nearest(a):
    result = []
    for i in range(len(a)):
        j = i - 1
        while j >= 0 and a[j] >= a[i]:
            j -= 1
        result.append(j)
    return result
""",

"sliding_max": """
def window_max(a, k):
    result = []
    for i in range(len(a) - k + 1):
        m = a[i]
        for j in range(i + 1, i + k):
            if a[j] > m:
                m = a[j]
        result.append(m)
    return result
""",

"histogram": """
def histogram(h):
    best = 0
    for i in range(len(h)):
        minimum = h[i]
        for j in range(i, len(h)):
            minimum = min(minimum, h[j])
            best = max(best, minimum * (j-i+1))
    return best
"""
}

if __name__ == "__main__":

    for name, source in examples.items():
        print("\n" + "=" * 60)
        print("TEST:", name)
        print_report(analyze(source))
