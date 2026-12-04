"""Sample program: mixes recognizable quadratic code with everyday constructs."""
from __future__ import annotations

THRESHOLD = 3


def previous_lower(prices: list[int]) -> list[int]:
    """For each day, the most recent earlier day with a strictly lower price."""
    answer = []
    for day in range(len(prices)):
        back = day - 1
        while back >= 0 and prices[back] >= prices[day]:
            back -= 1
        answer.append(back)
    return answer


def rolling_peak(series, width):
    peaks = []
    for start in range(len(series) - width + 1):
        peaks.append(max(series[start:start + width]))   # hidden O(width)
    return peaks


def skyline_area(heights):
    best = 0
    for i in range(len(heights)):
        low = heights[i]
        for j in range(i, len(heights)):
            low = min(low, heights[j])
            best = max(best, low * (j - i + 1))
    return best


def has_repeat(items):
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            if items[i] == items[j]:
                return True
    return False


def two_sum(nums, target):
    for i in range(len(nums)):
        for j in range(i + 1, len(nums)):
            if nums[i] + nums[j] == target:
                return i, j
    return None


def unique_in_order(xs):
    seen = []
    out = []
    for x in xs:
        if x not in seen:          # list membership: hidden O(n)
            seen.append(x)
            out.append(x)
    return out


def drain(queue):
    total = 0
    while queue:
        total += queue.pop(0)      # O(n) shift each time
    return total


def rolling_total(series, width):
    return [sum(series[i:i + width]) for i in range(len(series) - width + 1)]


def linked_groups(genes):
    """Group positions whose labels interleave (a..b..a..b), as in the overlap
    graph of a signed permutation; each position maps to its group's first."""
    n = len(genes)
    root = list(range(n))
    arcs = []
    for j in range(n):
        for i in range(j - 1, -1, -1):
            if genes[i] == genes[j]:
                arcs.append((i, j))
                break
    links = arcs + [(i, k) for i, j in arcs for k, l in arcs if i < k < j < l]
    for x, y in links:
        while root[x] != x:
            x = root[x]
        while root[y] != y:
            y = root[y]
        root[max(x, y)] = min(x, y)
    groups = []
    for x in range(n):
        while root[x] != x:
            x = root[x]
        groups.append(x)
    return groups


def outer(data):
    def inner(row):
        return [c * 2 for c in row]
    return [inner(r) for r in data]


class Grid:
    def __init__(self, cells):
        self.cells = cells

    def pairs(self):
        return [(a, b) for a in self.cells for b in self.cells if a < b]


async def fetch_all(urls):
    return [u.upper() for u in urls]


totals = [sum(range(k)) for k in range(THRESHOLD)]

if __name__ == "__main__":
    print("this must not run under analysis")
