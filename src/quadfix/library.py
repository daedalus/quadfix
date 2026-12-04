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
    # ---- pair with a given sum ------------------------------------------
    (
        "two_sum_pairs",
        "two_sum",
        False,
        """
def two_sum_pairs(nums, target):
    for i in range(len(nums)):
        for j in range(i + 1, len(nums)):
            if nums[i] + nums[j] == target:
                return i, j
    return None
""",
    ),
    # The textbook one-pass dict returns the pair with the smallest j, not the
    # smallest i: [0, 1, 2, 3], 3 gives (1, 2) instead of (0, 3).
    (
        "two_sum_onepass_decoy",
        "two_sum",
        True,
        """
def two_sum_onepass_decoy(nums, target):
    seen = {}
    for j, x in enumerate(nums):
        if target - x in seen:
            return seen[target - x], j
        seen[x] = j
    return None
""",
    ),
    # Last index of every value, then the first i whose complement occurs later.
    # Ints only: for floats t - x == y and x + y == t disagree (rounding), so
    # anything else takes the exact pairwise scan.
    (
        "two_sum_guarded",
        "two_sum",
        False,
        """
def two_sum_guarded(nums, target):
    if not (isinstance(target, int) and all(isinstance(x, int) for x in nums)):
        for i in range(len(nums)):
            for j in range(i + 1, len(nums)):
                if nums[i] + nums[j] == target:
                    return i, j
        return None
    last = {}
    for j, x in enumerate(nums):
        last[x] = j
    for i, x in enumerate(nums):
        if last.get(target - x, -1) > i:
            return i, nums.index(target - x, i + 1)
    return None
""",
    ),
    # ---- order-preserving deduplication --------------------------------
    (
        "unique_scan",
        "unique",
        False,
        """
def unique_scan(xs):
    seen = []
    out = []
    for x in xs:
        if x not in seen:
            seen.append(x)
            out.append(x)
    return out
""",
    ),
    # Raises on unhashable elements.
    (
        "unique_fromkeys_decoy",
        "unique",
        True,
        """
def unique_fromkeys_decoy(xs):
    return list(dict.fromkeys(xs))
""",
    ),
    # Set membership checks `is`, then ==, like list membership. Unhashable
    # elements fall back to the list scan. Precondition: hash consistent with ==.
    (
        "unique_guarded",
        "unique",
        False,
        """
def unique_guarded(xs):
    seen = set()
    out = []
    try:
        for x in xs:
            if x not in seen:
                seen.add(x)
                out.append(x)
        return out
    except TypeError:
        out = []
        for x in xs:
            if x not in out:
                out.append(x)
        return out
""",
    ),
    # ---- draining a FIFO queue -----------------------------------------
    (
        "drain_pop0",
        "drain",
        False,
        """
def drain_pop0(queue):
    total = 0
    while queue:
        total += queue.pop(0)
    return total
""",
    ),
    # pop() is O(1) but consumes back to front: float sums round differently.
    (
        "drain_pop_decoy",
        "drain",
        True,
        """
def drain_pop_decoy(queue):
    total = 0
    while queue:
        total += queue.pop()
    return total
""",
    ),
    # Same order, one pass, and the queue is still left empty.
    (
        "drain_iter",
        "drain",
        False,
        """
def drain_iter(queue):
    total = 0
    for x in queue:
        total += x
    queue.clear()
    return total
""",
    ),
    # ---- sliding-window sum --------------------------------------------
    (
        "wsum_slices",
        "window_sum",
        False,
        """
def wsum_slices(a, k):
    return [sum(a[i : i + k]) for i in range(len(a) - k + 1)]
""",
    ),
    # Running sum for any element type: float rounding drifts from sum().
    (
        "wsum_unguarded_decoy",
        "window_sum",
        True,
        """
def wsum_unguarded_decoy(a, k):
    n = len(a)
    if k > n:
        return []
    total = sum(a[:k])
    result = [total]
    for i in range(k, n):
        total += a[i] - a[i - k]
        result.append(total)
    return result
""",
    ),
    # Off by one: drops a[i - k + 1] instead of the element leaving the window.
    (
        "wsum_offbyone_decoy",
        "window_sum",
        True,
        """
def wsum_offbyone_decoy(a, k):
    n = len(a)
    if k > n:
        return []
    total = sum(a[:k])
    result = [total]
    for i in range(k, n):
        total += a[i] - a[i - k + 1]
        result.append(total)
    return result
""",
    ),
    # Running sum on ints only (exact); anything else keeps sum() per window.
    (
        "wsum_running",
        "window_sum",
        False,
        """
def wsum_running(a, k):
    n = len(a)
    if k > n or not all(isinstance(x, int) for x in a):
        return [sum(a[i : i + k]) for i in range(n - k + 1)]
    total = sum(a[:k])
    result = [total]
    for i in range(k, n):
        total += a[i] - a[i - k]
        result.append(total)
    return result
""",
    ),
    # ---- interleaving components (Bader, Moret, Yan 2001) --------------
    # Arcs join consecutive equal elements; crossing arcs (i < k < j < l) join
    # their labels. O(n^2) arcs scan plus O(arcs^2) crossings.
    (
        "interleave_arcs",
        "interleave",
        False,
        """
def interleave_arcs(a):
    n = len(a)
    root = list(range(n))
    arcs = []
    for j in range(n):
        for i in range(j - 1, -1, -1):
            if a[i] == a[j]:
                arcs.append((i, j))
                break
    links = arcs + [(i, k) for i, j in arcs for k, l in arcs if i < k < j < l]
    for x, y in links:
        while root[x] != x:
            x = root[x]
        while root[y] != y:
            y = root[y]
        root[max(x, y)] = min(x, y)
    result = []
    for x in range(n):
        while root[x] != x:
            x = root[x]
        result.append(x)
    return result
""",
    ),
    # Merges popped extents by start only: the tree on top keeps its own end,
    # pops early and the next lookup finds an empty stack ([0, 1, 0, 1]).
    (
        "interleave_ownend_decoy",
        "interleave",
        True,
        """
def interleave_ownend_decoy(a):
    n = len(a)
    first, last = {}, {}
    for i, x in enumerate(a):
        first.setdefault(x, i)
        last[x] = i
    parent = {}
    stack = []
    for i, x in enumerate(a):
        b = first[x]
        if i == b:
            stack.append([b, last[x]])
        while stack[-1][0] > b:
            parent[stack.pop()[0]] = b
        if i == stack[-1][1]:
            stack.pop()
    root = list(range(n))
    for i in range(n):
        root[i] = root[parent[i]] if i in parent else i
    return [root[first[x]] for x in a]
""",
    ),
    # Bader-Moret-Yan, Figure 2: one stack of active extents [begin, end]. A
    # label starting before the top tree but seen inside its extent overlaps
    # it (Lemma 1): pop, link, widen. NaN or unhashable elements are first
    # relabelled by their first equal position (quadratic, exact).
    (
        "interleave_stack",
        "interleave",
        False,
        """
def interleave_stack(a):
    n = len(a)
    try:
        set(a)
        keys = a if all(x == x for x in a) else None
    except TypeError:
        keys = None
    if keys is None:
        keys = [next((j for j in range(i) if a[j] == a[i]), i) for i in range(n)]
    first, last = {}, {}
    for i, x in enumerate(keys):
        first.setdefault(x, i)
        last[x] = i
    parent = {}
    stack = []
    for i, x in enumerate(keys):
        b = first[x]
        if i == b:
            stack.append([b, last[x]])
        end = last[x]
        while stack[-1][0] > b:
            top = stack.pop()
            end = max(end, top[1])
            parent[top[0]] = b
        stack[-1][1] = max(stack[-1][1], end)
        if i == stack[-1][1]:
            stack.pop()
    root = list(range(n))
    for i in range(n):
        root[i] = root[parent[i]] if i in parent else i
    return [root[first[x]] for x in keys]
""",
    ),
]
