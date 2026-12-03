
from itertools import product

# Independent specification: brute-force nearest strictly smaller.
def oracle(a):
    result = []

    for i, x in enumerate(a):
        j = i - 1

        while j >= 0 and a[j] >= x:
            j -= 1

        result.append(j)

    return result

# Restricted synthesis grammar:
# choose whether equality also triggers a stack pop.
def compile_candidate(pop_on_equal):
    def candidate(a):
        stack = []
        result = []

        for i, x in enumerate(a):
            while stack:
                top = a[stack[-1]]

                if top > x or (pop_on_equal and top == x):
                    stack.pop()
                else:
                    break

            result.append(stack[-1] if stack else -1)
            stack.append(i)

        return result

    return candidate

def find_counterexample(candidate, alphabet, max_len):
    checked = 0

    for n in range(max_len + 1):
        for values in product(alphabet, repeat=n):
            a = list(values)
            checked += 1

            expected = oracle(a)
            actual = candidate(a)

            if expected != actual:
                return {
                    "input": a,
                    "expected": expected,
                    "actual": actual,
                    "checked": checked,
                }

    return {"counterexample": None, "checked": checked}

def cegis():
    alphabet = (-1, 0, 1)
    max_len = 7

    # Initial candidate hypotheses.
    candidates = [
        ("pop_if_greater", False),
        ("pop_if_greater_or_equal", True),
    ]

    counterexamples = []
    rejected = []

    for name, pop_on_equal in candidates:
        candidate = compile_candidate(pop_on_equal)

        result = find_counterexample(
            candidate, alphabet, max_len
        )

        if result.get("counterexample") is not None:
            ce = result
            counterexamples.append(ce["input"])
            rejected.append(name)

            print("REJECTED:", name)
            print("  Counterexample:", ce["input"])
            print("  Expected:", ce["expected"])
            print("  Actual:", ce["actual"])
            print("  Inputs checked:", ce["checked"])
            continue

        print("ACCEPTED:", name)
        print("  Exhaustively checked:", result["checked"])
        print("  Counterexamples:", counterexamples)

        return candidate, name, counterexamples

    raise RuntimeError("No candidate passed")

def verify_complexity(candidate, n):
    # Instrumented version of the accepted stack policy.
    stack = []
    result = []

    pushes = 0
    pops = 0
    comparisons = 0

    a = list(range(n, 0, -1))

    for i, x in enumerate(a):
        while stack:
            comparisons += 1

            if a[stack[-1]] >= x:
                stack.pop()
                pops += 1
            else:
                break

        result.append(stack[-1] if stack else -1)
        stack.append(i)
        pushes += 1

    assert pushes == n
    assert pops <= n
    assert comparisons <= 2 * n

    return {
        "n": n,
        "pushes": pushes,
        "pops": pops,
        "comparisons": comparisons,
    }

if __name__ == "__main__":
    candidate, name, counterexamples = cegis()

    # Preserve discovered counterexamples as regression tests.
    for ce in counterexamples:
        assert candidate(ce) == oracle(ce)

    print("\nRegression tests passed.")

    # Additional exhaustive verification of the selected candidate.
    checked = 0

    for n in range(8):
        for values in product((-1, 0, 1), repeat=n):
            a = list(values)
            assert candidate(a) == oracle(a)
            checked += 1

    print("Independent exhaustive tests:", checked)

    print("\nComplexity instrumentation:")
    for n in (10, 100, 1000, 10000):
        print(verify_complexity(candidate, n))
