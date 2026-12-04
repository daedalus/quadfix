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
    # ---- sliding-window minimum ----------------------------------------
    (
        "swmin_scan",
        "sliding_window_min",
        False,
        """
def swmin_scan(a, k):
    return [min(a[i : i + k]) for i in range(len(a) - k + 1)]
""",
    ),
    (
        "swmin_deque",
        "sliding_window_min",
        False,
        """
def swmin_deque(a, k):
    q = deque()
    result = []
    for i, x in enumerate(a):
        while q and q[0] <= i - k:
            q.popleft()
        while q and a[q[-1]] >= x:
            q.pop()
        q.append(i)
        if i >= k - 1:
            result.append(a[q[0]])
    return result
""",
    ),
    # Never expires front indices: reports stale minima once the window slides.
    (
        "swmin_noexpiry_decoy",
        "sliding_window_min",
        True,
        """
def swmin_noexpiry_decoy(a, k):
    q = deque()
    result = []
    for i, x in enumerate(a):
        while q and a[q[-1]] >= x:
            q.pop()
        q.append(i)
        if i >= k - 1:
            result.append(a[q[0]])
    return result
""",
    ),
    # ---- merge two sorted lists ----------------------------------------
    (
        "merge_scan",
        "merge_two_sorted_lists",
        False,
        """
def merge_scan(a, b):
    out = []
    for x in list(a) + list(b):
        j = 0
        while j < len(out) and out[j] <= x:
            j += 1
        out.insert(j, x)
    return out
""",
    ),
    (
        "merge_two",
        "merge_two_sorted_lists",
        False,
        """
def merge_two(a, b):
    out = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i] <= b[j]:
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    out.extend(a[i:])
    out.extend(b[j:])
    return out
""",
    ),
    # Drops the remaining elements of the first list.
    (
        "merge_b_tail_decoy",
        "merge_two_sorted_lists",
        True,
        """
def merge_b_tail_decoy(a, b):
    out = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i] <= b[j]:
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    out.extend(b[j:])
    return out
""",
    ),
    # ---- prefix maximum ------------------------------------------------
    (
        "pmax_scan",
        "prefix_max",
        False,
        """
def pmax_scan(a):
    return [max(a[: i + 1]) for i in range(len(a))]
""",
    ),
    (
        "pmax_running",
        "prefix_max",
        False,
        """
def pmax_running(a):
    best = None
    result = []
    for x in a:
        if best is None or x > best:
            best = x
        result.append(best)
    return result
""",
    ),
    # Returns each element unchanged instead of the running maximum.
    (
        "pmax_identity_decoy",
        "prefix_max",
        True,
        """
def pmax_identity_decoy(a):
    return list(a)
""",
    ),
    # ---- majority vote (Boyer-Moore) -----------------------------------
    (
        "majority_scan",
        "majority_vote",
        False,
        """
def majority_scan(a):
    for x in a:
        if sum(1 for y in a if y == x) > len(a) // 2:
            return x
    return None
""",
    ),
    (
        "majority_boyer",
        "majority_vote",
        False,
        """
def majority_boyer(a):
    candidate = None
    count = 0
    for x in a:
        if count == 0:
            candidate = x
            count = 1
        elif x == candidate:
            count += 1
        else:
            count -= 1
    return candidate if sum(1 for x in a if x == candidate) > len(a) // 2 else None
""",
    ),
    # Returns the first element, which is often but not always the majority.
    (
        "majority_first_decoy",
        "majority_vote",
        True,
        """
def majority_first_decoy(a):
    return a[0] if a else None
""",
    ),
    # ---- cycle detection (Floyd tortoise/hare) -------------------------
    (
        "cycle_visited",
        "cycle_detection",
        False,
        """
def cycle_visited(a):
    n = len(a)
    if n == 0:
        return -1
    seen = set()
    x = 0
    while 0 <= x < n:
        if x in seen:
            return x
        seen.add(x)
        x = a[x]
    return -1
""",
    ),
    (
        "cycle_floyd",
        "cycle_detection",
        False,
        """
def cycle_floyd(a):
    n = len(a)
    if n == 0:
        return -1
    slow = fast = 0
    while True:
        slow = a[slow]
        fast = a[a[fast]]
        if slow == fast:
            break
    slow2 = 0
    while slow2 != slow:
        slow2 = a[slow2]
        slow = a[slow]
    return slow
""",
    ),
    # Returns the meeting point of the two pointers, not the cycle start.
    (
        "cycle_meeting_decoy",
        "cycle_detection",
        True,
        """
def cycle_meeting_decoy(a):
    n = len(a)
    if n == 0:
        return -1
    slow = fast = 0
    while True:
        slow = a[slow]
        fast = a[a[fast]]
        if slow == fast:
            return slow
""",
    ),
    # ---- counting sort -------------------------------------------------
    (
        "csort_quadratic",
        "counting_sort",
        False,
        """
def csort_quadratic(a):
    out = []
    for x in a:
        j = 0
        while j < len(out) and out[j] <= x:
            j += 1
        out.insert(j, x)
    return out
""",
    ),
    (
        "csort_counting",
        "counting_sort",
        False,
        """
def csort_counting(a):
    if not a:
        return []
    lo = min(a)
    hi = max(a)
    counts = [0] * (hi - lo + 1)
    for x in a:
        counts[x - lo] += 1
    out = []
    for c, k in enumerate(counts):
        out.extend([lo + c] * k)
    return out
""",
    ),
    # Forgets the offset, so negative values are indexed out of range.
    (
        "csort_nooffset_decoy",
        "counting_sort",
        True,
        """
def csort_nooffset_decoy(a):
    if not a:
        return []
    hi = max(a)
    counts = [0] * (hi + 1)
    for x in a:
        counts[x] += 1
    out = []
    for c, k in enumerate(counts):
        out.extend([c] * k)
    return out
""",
    ),
    # ---- next greater element ------------------------------------------
    (
        "nge_scan",
        "next_greater_element",
        False,
        """
def nge_scan(a):
    out = [-1] * len(a)
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[j] > a[i]:
                out[i] = a[j]
                break
    return out
""",
    ),
    (
        "nge_stack",
        "next_greater_element",
        False,
        """
def nge_stack(a):
    out = [-1] * len(a)
    stack = []
    for i in range(len(a) - 1, -1, -1):
        while stack and a[stack[-1]] <= a[i]:
            stack.pop()
        if stack:
            out[i] = a[stack[-1]]
        stack.append(i)
    return out
""",
    ),
    # Finds the nearest greater to the LEFT, not the right.
    (
        "nge_left_decoy",
        "next_greater_element",
        True,
        """
def nge_left_decoy(a):
    out = [-1] * len(a)
    stack = []
    for i in range(len(a)):
        while stack and a[stack[-1]] <= a[i]:
            stack.pop()
        if stack:
            out[i] = a[stack[-1]]
        stack.append(i)
    return out
""",
    ),
    # ---- levenshtein_dp -------------------------------------------------
    (
        "lev_dp_quadratic",
        "levenshtein_dp",
        False,
        """
def lev_dp_quadratic(a, b):
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    d = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(n + 1):
        d[0][i] = i
    for j in range(1, m + 1):
        d[j][0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            d[j][i] = min(d[j - 1][i] + 1, d[j][i - 1] + 1, d[j - 1][i - 1] + cost)
    return d[m][n]
""",
    ),
    (
        "lev_dp_two_row",
        "levenshtein_dp",
        False,
        """
def lev_dp_two_row(a, b):
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(prev[i] + 1, curr[i - 1] + 1, prev[i - 1] + cost)
        prev, curr = curr, prev
    return prev[n]
""",
    ),
    (
        "lev_dp_offbyone_decoy",
        "levenshtein_dp",
        True,
        """
def lev_dp_offbyone_decoy(a, b):
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 2 if a[i - 1] != b[j - 1] else 0
            curr[i] = min(prev[i] + 1, curr[i - 1] + 1, prev[i - 1] + cost)
        prev, curr = curr, prev
    return prev[n]
""",
    ),
    # ---- levenshtein_myers ----------------------------------------------
    (
        "lev_myers_fallback",
        "levenshtein_myers",
        False,
        """
def lev_myers_fallback(a, b):
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(prev[i] + 1, curr[i - 1] + 1, prev[i - 1] + cost)
        prev, curr = curr, prev
    return prev[n]
""",
    ),
    (
        "lev_myers_bitparallel",
        "levenshtein_myers",
        False,
        """
def lev_myers_bitparallel(a, b):
    if a == b:
        return 0
    if len(a) == 0:
        return len(b)
    if len(b) == 0:
        return len(a)
    if len(a) > len(b):
        a, b = b, a
    n, m = len(a), len(b)
    peq = [0] * 256
    for i, c in enumerate(a):
        peq[c] |= 1 << i
    mask = (1 << n) - 1
    high = 1 << (n - 1)
    pv, mv, score = mask, 0, n
    for c in b:
        eq = peq[c]
        xv = eq | mv
        xh = (((eq & pv) + pv) ^ pv) | eq
        ph = mv | (~(xh | pv) & mask)
        mh = pv & xh
        if ph & high:
            score += 1
        elif mh & high:
            score -= 1
        ph = ((ph << 1) | 1) & mask
        mh = (mh << 1) & mask
        pv = mh | (~(xv | ph) & mask)
        mv = ph & xv
    return score
""",
    ),
    (
        "lev_myers_wrong_sign_decoy",
        "levenshtein_myers",
        True,
        """
def lev_myers_wrong_sign_decoy(a, b):
    # Intentionally wrong: never updates score, just returns the initial n.
    if a == b:
        return 0
    if len(a) == 0:
        return len(b)
    if len(b) == 0:
        return len(a)
    if len(a) > len(b):
        a, b = b, a
    return len(a)
""",
    ),
    # ---- levenshtein_numpy ---------------------------------------------
    (
        "lev_np_quadratic",
        "levenshtein_numpy",
        False,
        """
def lev_np_quadratic(a, b):
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(prev[i] + 1, curr[i - 1] + 1, prev[i - 1] + cost)
        prev, curr = curr, prev
    return prev[n]
""",
    ),
    (
        "lev_np_vectorised",
        "levenshtein_numpy",
        False,
        """
def lev_np_vectorised(a, b):
    if isinstance(a, list):
        a = bytes(a)
    if isinstance(b, list):
        b = bytes(b)
    if a == b:
        return 0
    n, m = len(a), len(b)
    if n == 0:
        return m
    if m == 0:
        return n
    if n > m:
        a, b = b, a
        n, m = m, n
    import numpy as _np
    a_arr = _np.frombuffer(a, dtype=_np.uint8)
    b_arr = _np.frombuffer(b, dtype=_np.uint8)
    idx = _np.arange(m + 1, dtype=_np.int32)
    prev = idx.copy()
    curr = _np.empty(m + 1, dtype=_np.int32)
    diag = _np.empty(m, dtype=_np.int32)
    h = _np.empty(m + 1, dtype=_np.int32)
    for i in range(1, n + 1):
        curr[0] = i
        mism = a_arr[i - 1] != b_arr
        _np.add(prev[:-1], mism, out=diag, casting="unsafe")
        _np.add(prev[1:], 1, out=curr[1:])
        _np.minimum(curr[1:], diag, out=curr[1:])
        _np.subtract(curr, idx, out=h)
        _np.minimum.accumulate(h, out=h)
        _np.add(idx, h, out=curr)
        prev, curr = curr, prev
    return int(prev[m])
""",
    ),
    (
        "lev_np_noimport_decoy",
        "levenshtein_numpy",
        True,
        """
def lev_np_noimport_decoy(a, b):
    # Always returns 0, wrong whenever a != b
    return 0
""",
    ),
    # ---- levenshtein_coarse --------------------------------------------
    (
        "lev_coarse_quadratic",
        "levenshtein_coarse",
        False,
        """
def lev_coarse_quadratic(a, b):
    n = max(len(a), len(b))
    block = 64
    diff = 0
    for i in range((n + block - 1) // block):
        start = i * block
        end = min(start + block, len(a))
        block_a = a[start:end]
        block_b = b[start:end] if start < len(b) else b""
        if block_a != block_b:
            diff += 1
    return diff
""",
    ),
    (
        "lev_coarse_blockdiff",
        "levenshtein_coarse",
        False,
        """
def lev_coarse_blockdiff(a, b):
    n = max(len(a), len(b))
    block = 64
    diff = 0
    for i in range((n + block - 1) // block):
        start = i * block
        end = min(start + block, len(a))
        block_a = a[start:end]
        block_b = b[start:end] if start < len(b) else b""
        if block_a != block_b:
            diff += 1
    return diff
""",
    ),
    (
        "lev_coarse_nooffset_decoy",
        "levenshtein_coarse",
        True,
        """
def lev_coarse_nooffset_decoy(a, b):
    # Always returns len(a), wrong whenever a != b (most cases).
    return len(a)
""",
    ),
    # ---- hamming_distance ----------------------------------------------
    (
        "ham_quadratic",
        "hamming_distance",
        False,
        """
def ham_quadratic(a, b):
    return sum(x != y for x, y in zip(a, b, strict=True))
""",
    ),
    (
        "ham_fast",
        "hamming_distance",
        False,
        """
def ham_fast(a, b):
    import numpy as _np
    a = bytes(a)
    b = bytes(b)
    return int(
        _np.count_nonzero(_np.frombuffer(a, dtype=_np.uint8) != _np.frombuffer(b, dtype=_np.uint8))
    )
""",
    ),
    (
        "ham_wrong_length_decoy",
        "hamming_distance",
        True,
        """
def ham_wrong_length_decoy(a, b):
    max_len = max(len(a), len(b))
    a_pad = a + b"\\xff" * (max_len - len(a))
    b_pad = b + b"\\xff" * (max_len - len(b))
    return sum(x != y for x, y in zip(a_pad, b_pad))
""",
    ),
    # ---- levenshtein_similarity ----------------------------------------
    (
        "sim_dp_normalised",
        "levenshtein_similarity",
        False,
        """
def sim_dp_normalised(a, b):
    if not a and not b:
        return 1.0
    n, m = len(a), len(b)
    if n == 0:
        return 1.0 - m / m if m else 1.0
    if m == 0:
        return 1.0 - n / n if n else 1.0
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(prev[i] + 1, curr[i - 1] + 1, prev[i - 1] + cost)
        prev, curr = curr, prev
    dist = prev[n]
    max_len = max(len(a), len(b))
    return 1.0 - dist / max_len if max_len > 0 else 1.0
""",
    ),
    (
        "sim_myers_normalised",
        "levenshtein_similarity",
        False,
        """
def sim_myers_normalised(a, b):
    if not a and not b:
        return 1.0
    if len(a) == 0:
        return 0.0
    if len(b) == 0:
        return 0.0
    if len(a) > len(b):
        a, b = b, a
    n, m = len(a), len(b)
    peq = [0] * 256
    for i, c in enumerate(a):
        peq[c] |= 1 << i
    mask = (1 << n) - 1
    high = 1 << (n - 1)
    pv, mv, score = mask, 0, n
    for c in b:
        eq = peq[c]
        xv = eq | mv
        xh = (((eq & pv) + pv) ^ pv) | eq
        ph = mv | (~(xh | pv) & mask)
        mh = pv & xh
        if ph & high:
            score += 1
        elif mh & high:
            score -= 1
        ph = ((ph << 1) | 1) & mask
        mh = (mh << 1) & mask
        pv = mh | (~(xv | ph) & mask)
        mv = ph & xv
    max_len = max(len(a), len(b))
    return 1.0 - score / max_len if max_len > 0 else 1.0
""",
    ),
    (
        "sim_leftright_swap",
        "levenshtein_similarity",
        True,
        """
def sim_leftright_swap(a, b):
    if not a and not b:
        return 1.0
    from collections import deque
    n, m = len(a), len(b)
    if n == 0:
        return 0.0
    if m == 0:
        return 0.0
    prev = list(range(n + 1))
    curr = [0] * (n + 1)
    for j in range(1, m + 1):
        curr[0] = j
        for i in range(1, n + 1):
            cost = 0 if a[i - 1] == b[j - 1] else 1
            curr[i] = min(prev[i] + 1, curr[i - 1] + 1, prev[i - 1] + cost)
        prev, curr = curr, prev
    dist = prev[n]
    max_len = min(len(a), len(b))
    return 1.0 - dist / max_len if max_len > 0 else 1.0
""",
    ),
]
