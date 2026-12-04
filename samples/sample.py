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
