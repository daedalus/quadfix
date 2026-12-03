
from collections import deque
from random import Random

# --------------------------------------------------
# Instrumentation
# --------------------------------------------------

def new_stats():
    return {"pushes": 0, "pops": 0, "comparisons": 0}

# --------------------------------------------------
# 1. Nearest smaller element to the left
# --------------------------------------------------

def nearest_smaller(a, stats=None):
    stats = stats if stats is not None else new_stats()
    stack = []
    result = []

    for i, x in enumerate(a):
        while stack:
            stats["comparisons"] += 1
            if a[stack[-1]] < x:
                break
            stack.pop()
            stats["pops"] += 1

        result.append(stack[-1] if stack else -1)

        stack.append(i)
        stats["pushes"] += 1

    return result

def nearest_smaller_brute(a):
    result = []

    for i in range(len(a)):
        j = i - 1

        while j >= 0 and a[j] >= a[i]:
            j -= 1

        result.append(j)

    return result

# --------------------------------------------------
# 2. Sliding-window maximum
# --------------------------------------------------

def sliding_max(a, k, stats=None):
    if not 1 <= k <= len(a):
        raise ValueError("Require 1 <= k <= len(a)")

    stats = stats if stats is not None else new_stats()
    q = deque()
    result = []

    for i, x in enumerate(a):

        # Remove expired indices.
        while q and q[0] <= i - k:
            q.popleft()
            stats["pops"] += 1

        # Remove dominated candidates.
        while q:
            stats["comparisons"] += 1
            if a[q[-1]] > x:
                break
            q.pop()
            stats["pops"] += 1

        q.append(i)
        stats["pushes"] += 1

        if i >= k - 1:
            result.append(a[q[0]])

    return result

def sliding_max_brute(a, k):
    if not 1 <= k <= len(a):
        raise ValueError("Require 1 <= k <= len(a)")

    return [
        max(a[i:i+k])
        for i in range(len(a) - k + 1)
    ]

# --------------------------------------------------
# 3. Largest rectangle in a histogram
# --------------------------------------------------

def largest_rectangle(h, stats=None):
    if any(x < 0 for x in h):
        raise ValueError("Heights must be nonnegative")

    stats = stats if stats is not None else new_stats()
    stack = []
    best = 0
    n = len(h)

    for i in range(n + 1):
        current = h[i] if i < n else 0

        while stack:
            stats["comparisons"] += 1
            if h[stack[-1]] <= current:
                break

            j = stack.pop()
            stats["pops"] += 1

            height = h[j]
            left = stack[-1] if stack else -1
            width = i - left - 1

            best = max(best, height * width)

        if i < n:
            stack.append(i)
            stats["pushes"] += 1

    return best

def largest_rectangle_brute(h):
    best = 0

    for i in range(len(h)):
        minimum = float("inf")

        for j in range(i, len(h)):
            minimum = min(minimum, h[j])
            best = max(best, minimum * (j - i + 1))

    return best

# --------------------------------------------------
# Differential testing
# --------------------------------------------------

def verify(seed=42, trials=10000):
    rng = Random(seed)

    for trial in range(trials):
        n = rng.randint(1, 100)
        a = [rng.randint(0, 100) for _ in range(n)]

        # Nearest smaller
        assert nearest_smaller(a) == nearest_smaller_brute(a)

        # Sliding maximum
        k = rng.randint(1, n)
        assert sliding_max(a, k) == sliding_max_brute(a, k)

        # Histogram
        assert largest_rectangle(a) == largest_rectangle_brute(a)

    print(f"PASS: {trials} randomized tests")

# --------------------------------------------------
# Structural complexity verification
# --------------------------------------------------

def complexity_test(n):
    a = list(range(n, 0, -1))

    for name, algorithm in [
        ("nearest_smaller", nearest_smaller),
        ("sliding_max", lambda x, s: sliding_max(x, max(1, n // 2), s)),
        ("largest_rectangle", largest_rectangle)
    ]:
        stats = new_stats()
        algorithm(a, stats)

        assert stats["pushes"] <= n
        assert stats["pops"] <= n

        print(name, stats)

if __name__ == "__main__":
    verify()

    print("\nComplexity checks:")
    for n in [100, 1000, 10000, 100000]:
        print(f"\nn = {n}")
        complexity_test(n)
