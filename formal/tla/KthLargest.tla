----------------------------- MODULE KthLargest -----------------------------
(***************************************************************************)
(* kth_largest_heap from library.toml (number path) as a state machine,    *)
(* checked against the `kth_largest` specification on every list of length *)
(* <= MaxLen over Vals and every k in 1..len(a). heapq.nlargest(k, a)      *)
(* keeps a min-heap of the k largest items seen; the heap is modelled as   *)
(* a bag (a count per value), its root as the least value with a count.    *)
(*                                                                         *)
(*   for x in a: if len(heap) < k: push x                                  *)
(*               elif x > heap[0]: replace the root by x                   *)
(*   return heap[0]                                                        *)
(*                                                                         *)
(* Decoy = TRUE is kth_largest_distinct_decoy: duplicates are dropped      *)
(* first, and too few distinct values raise IndexError (res = -1, never a  *)
(* value of Vals; KthLargest_decoy.cfg).                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 1..MaxLen }

Above(a, v) == Cardinality({ q \in 1..Len(a) : a[q] > v })
AtLeast(a, v) == Cardinality({ q \in 1..Len(a) : a[q] >= v })

\* oracle_kth_largest: fewer than k items above v, at least k at or above v
Oracle(a, k) == CHOOSE v \in { a[q] : q \in 1..Len(a) } : Above(a, v) < k /\ k <= AtLeast(a, v)

RECURSIVE BagSize(_, _)
BagSize(h, vs) == IF vs = {} THEN 0 ELSE LET v == CHOOSE v \in vs : TRUE IN h[v] + BagSize(h, vs \ {v})

Root(h) == CHOOSE v \in Vals : h[v] > 0 /\ \A w \in Vals : h[w] > 0 => v <= w

\* the decoy: the k-th of the distinct values, descending
Distinct(a, k) == LET d == { a[q] : q \in 1..Len(a) }
                  IN IF Cardinality(d) < k THEN -1
                     ELSE CHOOSE v \in d : Cardinality({ w \in d : w > v }) = k - 1

VARIABLES a, k, i, heap, res, fin
vars == <<a, k, i, heap, res, fin>>

Init ==
    /\ a \in Inputs
    /\ k \in 1..Len(a)
    /\ i = 1
    /\ heap = [v \in Vals |-> 0]
    /\ res = 0
    /\ fin = FALSE

Step ==
    /\ ~Decoy /\ i <= Len(a)
    /\ heap' = IF BagSize(heap, Vals) < k THEN [heap EXCEPT ![a[i]] = @ + 1]
               ELSE IF a[i] > Root(heap)
                    THEN [[heap EXCEPT ![Root(heap)] = @ - 1] EXCEPT ![a[i]] = @ + 1]
                    ELSE heap
    /\ i' = i + 1
    /\ UNCHANGED <<a, k, res, fin>>

Finish ==
    /\ ~fin /\ (Decoy \/ i > Len(a))
    /\ res' = IF Decoy THEN Distinct(a, k) ELSE Root(heap)
    /\ fin' = TRUE
    /\ UNCHANGED <<a, k, i, heap>>

Done == fin /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ k \in 1..MaxLen /\ i \in 1..(MaxLen + 1)

\* the heap holds min(k, i - 1) items: the largest of the prefix read so far
HeapSize == ~Decoy => BagSize(heap, Vals) = IF i - 1 < k THEN i - 1 ELSE k
HeapTop == ~Decoy /\ i - 1 >= k => Root(heap) = Oracle(SubSeq(a, 1, i - 1), k)

FinalCorrect == fin => res = Oracle(a, k)

Terminates == <>fin
=============================================================================
