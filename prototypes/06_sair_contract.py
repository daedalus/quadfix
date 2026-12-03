
from itertools import product

def semantic_oracle(a):
    result = []

    for i in range(len(a)):
        candidates = [
            j for j in range(i)
            if a[j] < a[i]
        ]

        result.append(
            max(candidates) if candidates else -1
        )

    return result

def verify_contract(algorithm, domain, max_n=8):

    tests = 0

    for n in range(max_n + 1):
        for a in product(domain, repeat=n):

            expected = semantic_oracle(a)
            actual = algorithm(list(a))

            assert actual == expected, {
                "input": a,
                "expected": expected,
                "actual": actual
            }

            tests += 1

    return tests

def nearest_brute(a):
    result = []

    for i in range(len(a)):
        j = i - 1

        while j >= 0 and a[j] >= a[i]:
            j -= 1

        result.append(j)

    return result

def nearest_stack(a):
    result = []
    stack = []

    for i, x in enumerate(a):

        while stack and a[stack[-1]] >= x:
            stack.pop()

        result.append(
            stack[-1] if stack else -1
        )

        stack.append(i)

    return result

if __name__ == "__main__":

    domain = [-1, 0, 1, 2]

    for algorithm in [nearest_brute, nearest_stack]:

        count = verify_contract(
            algorithm,
            domain,
            max_n=8
        )

        print(
            algorithm.__name__,
            "verified test cases:",
            count
        )
