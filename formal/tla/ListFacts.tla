------------------------------ MODULE ListFacts ------------------------------
(***************************************************************************)
(* quadfix's list facts (specs.sorted_args, specs.item_floors, analysis.   *)
(* _list_facts) on merge_two_sorted_lists and trapping_rain_water. The     *)
(* spec's cases hold sorted lists only, or items >= 0 only; an insertion   *)
(* merge or a per-bar scan is defined on every list, and the spliced       *)
(* function must still agree with it there:                                *)
(*                                                                         *)
(*   if <ints> and a == sorted(a) and b == sorted(b): return merge(a, b)   *)
(*   if <ints> and min(h, default=0) >= 0: return water(h)                 *)
(*   <original body>                                                       *)
(*                                                                         *)
(* Guarded = FALSE is quadfix before the fix (items checked for type only) *)
(* TLC should report a violation (ListFacts_decoy.cfg). 1-based indexes.   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Depth, Guarded

\* items reach Depth below 0, the smallest item trapping_rain_water verifies
Items == { v - Depth : v \in Vals }
Lists == UNION { [1..n -> Items] : n \in 0..MaxLen }

Max(x, y) == IF x >= y THEN x ELSE y
Min(x, y) == IF x <= y THEN x ELSE y

Sorted(s) == \A i, j \in 1..Len(s) : i < j => s[i] <= s[j]
NonNegative(s) == \A i \in 1..Len(s) : s[i] >= 0

-----------------------------------------------------------------------------
\* merge_scan: each x of t goes in front of the first item above it
RECURSIVE Insert(_, _)
Insert(s, x) ==
    IF s = << >> \/ Head(s) > x THEN <<x>> \o s ELSE <<Head(s)>> \o Insert(Tail(s), x)

RECURSIVE InsertAll(_, _)
InsertAll(s, t) == IF t = << >> THEN s ELSE InsertAll(Insert(s, Head(t)), Tail(t))

\* the two-pointer merge
RECURSIVE Merge(_, _)
Merge(s, t) ==
    IF s = << >> THEN t
    ELSE IF t = << >> THEN s
    ELSE IF Head(s) < Head(t) THEN <<Head(s)>> \o Merge(Tail(s), t)
    ELSE <<Head(t)>> \o Merge(s, Tail(t))

SplicedMerge(s, t) ==
    IF Guarded /\ ~(Sorted(s) /\ Sorted(t)) THEN InsertAll(s, t) ELSE Merge(s, t)

-----------------------------------------------------------------------------
\* rain_per_bar: min(highest up to i, highest from i) - h[i], summed
RECURSIVE Highest(_)
Highest(s) == IF Len(s) = 1 THEN s[1] ELSE Max(Head(s), Highest(Tail(s)))

RECURSIVE PerBar(_, _)
PerBar(h, i) ==
    IF i > Len(h) THEN 0
    ELSE Min(Highest(SubSeq(h, 1, i)), Highest(SubSeq(h, i, Len(h)))) - h[i] + PerBar(h, i + 1)

\* rain_two_pointer: both running maxima start at 0
RECURSIVE Walk(_, _, _, _, _, _)
Walk(h, l, r, lm, rm, total) ==
    IF l >= r THEN total
    ELSE IF h[l] < h[r]
         THEN IF h[l] >= lm THEN Walk(h, l + 1, r, h[l], rm, total)
                            ELSE Walk(h, l + 1, r, lm, rm, total + lm - h[l])
         ELSE IF h[r] >= rm THEN Walk(h, l, r - 1, lm, h[r], total)
                            ELSE Walk(h, l, r - 1, lm, rm, total + rm - h[r])

SplicedWater(h) ==
    IF Guarded /\ ~NonNegative(h) THEN PerBar(h, 1) ELSE Walk(h, 1, Len(h), 0, 0, 0)

-----------------------------------------------------------------------------
VARIABLES a, b
vars == <<a, b>>

Init == a \in Lists /\ b \in Lists
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

TypeOK == a \in Lists /\ b \in Lists

\* the rewritten functions behave as the originals on every list
MergeAgrees == SplicedMerge(a, b) = InsertAll(a, b)
WaterAgrees == SplicedWater(a) = PerBar(a, 1)

\* on the verified lists the replacement runs: the guard costs none of them
FastOnVerified ==
    /\ Sorted(a) /\ Sorted(b) => SplicedMerge(a, b) = Merge(a, b)
    /\ NonNegative(a) => SplicedWater(a) = Walk(a, 1, Len(a), 0, 0, 0)
=============================================================================
