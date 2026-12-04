"""Reference implementations as source strings (slow, fast and decoys)."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from .common import load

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
