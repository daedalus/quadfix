--------------------------- MODULE ComparisonSort ---------------------------
(***************************************************************************)
(* cmpsort_merge from library.toml as a state machine, checked against     *)
(* the `comparison_sort` specification on every input of length <= MaxLen  *)
(* with values in -Span..Span (ints stand for any total order).            *)
(*                                                                         *)
(*   def cmpsort_merge(a):                                                 *)
(*       src = list(a); n = len(src); width = 1                            *)
(*       while width < n:                                                  *)
(*           dst = []                                                      *)
(*           for lo in range(0, n, 2 * width):                             *)
(*               mid = min(lo + width, n); hi = min(lo + 2 * width, n)     *)
(*               i = lo; j = mid                                           *)
(*               while i < mid and j < hi:                                 *)
(*                   if src[j] < src[i]: dst.append(src[j]); j += 1        *)
(*                   else: dst.append(src[i]); i += 1                      *)
(*               dst.extend(src[i:mid])                                    *)
(*               dst.extend(src[j:hi])        # missing in the decoy       *)
(*           src = dst; width *= 2                                         *)
(*       return src                                                        *)
(*                                                                         *)
(* KeepTail = TRUE  is cmpsort_merge.                                      *)
(* KeepTail = FALSE is cmpsort_merge_tail_decoy: the right run's tail is   *)
(* dropped, [0, 1] gives [0] (ComparisonSort_decoy.cfg).                   *)
(* Python index k is TLA+ index k + 1; src[i:mid] is SubSeq(src, i+1, mid).*)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Span, MaxLen, KeepTail

Vals == -Span..Span
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Min2(x, y) == IF x < y THEN x ELSE y
Count(s, v) == Cardinality({ p \in 1..Len(s) : s[p] = v })
SortedSeq(s) == \A p \in 1..(Len(s) - 1) : s[p] <= s[p+1]
SameCounts(s, t) == \A v \in Vals : Count(s, v) = Count(t, v)

\* oracle_comparison_sort: sorted(a), i.e. sorted and with the same counts.
IsSortedOf(s, t) == Len(s) = Len(t) /\ SortedSeq(s) /\ SameCounts(s, t)

VARIABLES a, src, dst, width, lo, mid, hi, i, j, pc
vars == <<a, src, dst, width, lo, mid, hi, i, j, pc>>

n == Len(a)

Init ==
    /\ a \in Inputs
    /\ src = a
    /\ dst = << >>
    /\ width = 1
    /\ lo = 0 /\ mid = 0 /\ hi = 0 /\ i = 0 /\ j = 0
    /\ pc = "outer"

\* while width < n: dst = []
OuterStep ==
    /\ pc = "outer"
    /\ IF width >= n
       THEN pc' = "done" /\ UNCHANGED <<dst, lo>>
       ELSE dst' = << >> /\ lo' = 0 /\ pc' = "block"
    /\ UNCHANGED <<a, src, width, mid, hi, i, j>>

\* for lo in range(0, n, 2 * width): set up one pair of runs
BlockStep ==
    /\ pc = "block"
    /\ IF lo >= n
       THEN /\ src' = dst /\ width' = 2 * width /\ pc' = "outer"
            /\ UNCHANGED <<mid, hi, i, j>>
       ELSE /\ mid' = Min2(lo + width, n)
            /\ hi' = Min2(lo + 2 * width, n)
            /\ i' = lo
            /\ j' = Min2(lo + width, n)
            /\ pc' = "merge"
            /\ UNCHANGED <<src, width>>
    /\ UNCHANGED <<a, dst, lo>>

\* one comparison, or the tails once a run is used up
MergeStep ==
    /\ pc = "merge"
    /\ IF i < mid /\ j < hi
       THEN IF src[j + 1] < src[i + 1]
            THEN dst' = Append(dst, src[j + 1]) /\ j' = j + 1 /\ UNCHANGED <<i, lo, pc>>
            ELSE dst' = Append(dst, src[i + 1]) /\ i' = i + 1 /\ UNCHANGED <<j, lo, pc>>
       ELSE /\ dst' = dst \o SubSeq(src, i + 1, mid)
                          \o (IF KeepTail THEN SubSeq(src, j + 1, hi) ELSE << >>)
            /\ lo' = lo + 2 * width
            /\ pc' = "block"
            /\ UNCHANGED <<i, j>>
    /\ UNCHANGED <<a, src, width, mid, hi>>

Done == pc = "done" /\ UNCHANGED vars

Next == OuterStep \/ BlockStep \/ MergeStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(OuterStep \/ BlockStep \/ MergeStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ width \in {1, 2, 4, 8, 16}
    /\ pc \in {"outer", "block", "merge", "done"}

FinalCorrect == pc = "done" => IsSortedOf(src, a)

\* Between passes src is a permutation of a, sorted in runs of `width`.
RunsSorted ==
    (KeepTail /\ pc = "outer") =>
        /\ SameCounts(src, a) /\ Len(src) = n
        /\ \A k \in 0..((n - 1) \div width) :
             SortedSeq(SubSeq(src, k * width + 1, Min2((k + 1) * width, n)))

\* Merging: dst is the sorted runs before lo, then a sorted prefix of the
\* current pair, every item of it <= the items still to take.
MergeInvariant ==
    (KeepTail /\ pc = "merge") =>
        LET part == SubSeq(dst, lo + 1, Len(dst))
            rest == SubSeq(src, i + 1, mid) \o SubSeq(src, j + 1, hi)
        IN  /\ Len(dst) = lo + (i - lo) + (j - mid)
            /\ SortedSeq(part)
            /\ \A p \in 1..Len(part), q \in 1..Len(rest) : part[p] <= rest[q]

\* O(n log n): each pass appends n items, and there are ceil(log2 n) passes.
Bounded == Len(dst) <= n /\ width <= 2 * MaxLen

Terminates == <>(pc = "done")
=============================================================================
