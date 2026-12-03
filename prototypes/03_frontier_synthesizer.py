
from dataclasses import dataclass
from itertools import product
from random import Random
from collections import deque

# ==========================================================
# Problem specification
# ==========================================================

@dataclass
class Problem:
    name: str
    window: int
    objective: str = "max"

@dataclass
class Hypothesis:
    name: str
    dominates: object
    explanation: str

# ==========================================================
# Reference implementation
# ==========================================================

def reference(a, k):
    return [
        max(a[i:i+k])
        for i in range(len(a)-k+1)
    ]

# ==========================================================
# Hypothesis generation
# ==========================================================

def generate_hypotheses(problem):

    if problem.objective == "max":
        return [
            Hypothesis(
                "new >= old",
                lambda old, new: new >= old,
                "Newer candidate is at least as large."
            ),
            Hypothesis(
                "new > old",
                lambda old, new: new > old,
                "Newer candidate is strictly larger."
            )
        ]

    if problem.objective == "min":
        return [
            Hypothesis(
                "new <= old",
                lambda old, new: new <= old,
                "Newer candidate is at most as large."
            ),
            Hypothesis(
                "new < old",
                lambda old, new: new < old,
                "Newer candidate is strictly smaller."
            )
        ]

    raise ValueError("Unsupported objective")

# ==========================================================
# Dominance checker
# ==========================================================

def check_dominance(problem, hypothesis, domain=range(4), max_n=7):
    """
    Exhaustively tests small sequences against the
    reference implementation.

    This is empirical finite-domain validation,
    not a mathematical proof for arbitrary inputs.
    """

    for n in range(1, max_n + 1):
        for a in product(domain, repeat=n):

            k = min(problem.window, n)

            if k < 1:
                continue

            expected = reference(a, k)
            actual = compile_frontier(
                a, k, hypothesis
            )

            if expected != actual:
                return False, {
                    "input": a,
                    "expected": expected,
                    "actual": actual
                }

    return True, None

# ==========================================================
# Frontier compiler
# ==========================================================

def compile_frontier(a, k, hypothesis):

    q = deque()
    result = []

    for i, value in enumerate(a):

        # Expire candidates outside the window.
        while q and q[0] <= i-k:
            q.popleft()

        # Remove dominated candidates.
        while q and hypothesis.dominates(
            a[q[-1]], value
        ):
            q.pop()

        q.append(i)

        if i >= k-1:
            result.append(a[q[0]])

    return result

# ==========================================================
# Synthesis procedure
# ==========================================================

def synthesize(problem):

    hypotheses = generate_hypotheses(problem)

    for h in hypotheses:

        valid, counterexample = check_dominance(
            problem, h
        )

        print("Hypothesis:", h.name)
        print("Valid on test domain:", valid)

        if valid:
            print("Accepted candidate:", h.explanation)
            return h

        print("Counterexample:", counterexample)

    raise RuntimeError("No valid candidate found")

# ==========================================================
# Randomized verification
# ==========================================================

def randomized_verify(hypothesis, trials=10000):

    rng = Random(42)

    for _ in range(trials):

        n = rng.randint(1, 200)
        k = rng.randint(1, n)

        a = [
            rng.randint(-100, 100)
            for _ in range(n)
        ]

        expected = reference(a, k)
        actual = compile_frontier(a, k, hypothesis)

        assert expected == actual, (
            a, k, expected, actual
        )

    print("Randomized verification passed:", trials)

# ==========================================================
# Execution
# ==========================================================

if __name__ == "__main__":

    problem = Problem(
        name="Sliding window maximum",
        window=4,
        objective="max"
    )

    candidate = synthesize(problem)

    randomized_verify(candidate)

    sample = [4, 2, 12, 3, 8, 7, 15, 1]

    print("Input:", sample)
    print("Reference:", reference(sample, 4))
    print("Synthesized:",
          compile_frontier(sample, 4, candidate))
