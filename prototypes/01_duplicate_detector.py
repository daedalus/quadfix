
import ast
from dataclasses import dataclass

@dataclass
class Optimization:
    function: str
    pattern: str
    original_complexity: str
    candidate_complexity: str
    replacement: str
    preconditions: str

def is_name(node, name):
    return isinstance(node, ast.Name) and node.id == name

def is_len(node, name):
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "len"
        and len(node.args) == 1
        and is_name(node.args[0], name)
    )

def is_range(node, *args):
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "range"
        and len(node.args) == len(args)
        and all(
            ast.dump(a) == ast.dump(b)
            for a, b in zip(node.args, args)
        )
    )

def is_subscript(node, sequence, index):
    return (
        isinstance(node, ast.Subscript)
        and is_name(node.value, sequence)
        and is_name(node.slice, index)
    )

def is_true_return(node):
    return (
        isinstance(node, ast.Return)
        and isinstance(node.value, ast.Constant)
        and node.value.value is True
    )

def is_false_return(node):
    return (
        isinstance(node, ast.Return)
        and isinstance(node.value, ast.Constant)
        and node.value.value is False
    )

def detect_duplicate_loop(fn):
    if fn.decorator_list or len(fn.args.args) != 1:
        return None

    a = fn.args.args[0].arg

    if len(fn.body) != 2 or not is_false_return(fn.body[1]):
        return None

    outer = fn.body[0]

    if not isinstance(outer, ast.For):
        return None

    i = outer.target.id if isinstance(outer.target, ast.Name) else None
    if i is None:
        return None

    if not is_range(outer.iter, ast.Call(
        func=ast.Name(id="len", ctx=ast.Load()),
        args=[ast.Name(id=a, ctx=ast.Load())],
        keywords=[]
    )):
        return None

    if len(outer.body) != 1:
        return None

    inner = outer.body[0]
    if not isinstance(inner, ast.For):
        return None

    j = inner.target.id if isinstance(inner.target, ast.Name) else None
    if j is None:
        return None

    start = ast.BinOp(
        left=ast.Name(id=i, ctx=ast.Load()),
        op=ast.Add(),
        right=ast.Constant(value=1)
    )

    if not is_range(inner.iter, start, ast.Call(
        func=ast.Name(id="len", ctx=ast.Load()),
        args=[ast.Name(id=a, ctx=ast.Load())],
        keywords=[]
    )):
        return None

    if len(inner.body) != 1:
        return None

    condition = inner.body[0]

    if not isinstance(condition, ast.If) or condition.orelse:
        return None

    if len(condition.body) != 1 or not is_true_return(condition.body[0]):
        return None

    test = condition.test

    if not isinstance(test, ast.Compare):
        return None

    if len(test.ops) != 1 or not isinstance(test.ops[0], ast.Eq):
        return None

    if len(test.comparators) != 1:
        return None

    left, right = test.left, test.comparators[0]

    valid = (
        is_subscript(left, a, i)
        and is_subscript(right, a, j)
    ) or (
        is_subscript(left, a, j)
        and is_subscript(right, a, i)
    )

    if not valid:
        return None

    return Optimization(
        function=fn.name,
        pattern="Pairwise duplicate detection",
        original_complexity="O(n^2)",
        candidate_complexity="Expected O(n)",
        replacement=f"def {fn.name}({a}):\n    return len(set({a})) != len({a})",
        preconditions=(
            "Elements must be hashable, equality/hash semantics "
            "must be consistent, and equality must have no "
            "relevant side effects."
        )
    )

def analyze(source):
    tree = ast.parse(source)
    results = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if isinstance(node, ast.FunctionDef):
                result = detect_duplicate_loop(node)
                if result:
                    results.append(result)

    return results

if __name__ == "__main__":
    source = """
def has_duplicate(a):
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[i] == a[j]:
                return True
    return False
"""

    for result in analyze(source):
        print("Function:", result.function)
        print("Pattern:", result.pattern)
        print("Complexity:", result.original_complexity,
              "->", result.candidate_complexity)
        print("Preconditions:", result.preconditions)
        print("Candidate:\\n", result.replacement)
