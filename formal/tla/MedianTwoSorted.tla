--------------------------- MODULE MedianTwoSorted ---------------------------
(***************************************************************************)
(* median_partition as a state machine: binary search for the cut of the   *)
(* shorter list, the left half holding (n + m + 1) div 2 items. Checked     *)
(* against the merge-and-index oracle for every pair of sorted sequences   *)
(* of length <= MaxLen over Vals.                                          *)
(* OffByOne = TRUE is median_offbyone_decoy: the left half is one item     *)
(* short for odd totals (TLC should report a violation of FinalCorrect).   *)
(* None is a model value standing for "no item on this side".              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Vals, OffByOne, None

Seqs == UNION {[1..m -> Vals] : m \in 0..MaxLen}

SortedSeqs == {s \in Seqs : \A i \in 1..Len(s) - 1 : s[i] <= s[i + 1]}

RECURSIVE Sort(_), Insert(_, _)
Insert(x, s) ==
    IF Len(s) = 0 THEN <<x>>
    ELSE IF x <= Head(s) THEN <<x>> \o s
    ELSE <<Head(s)>> \o Insert(x, Tail(s))
Sort(s) == IF Len(s) = 0 THEN <<>> ELSE Insert(Head(s), Sort(Tail(s)))

LowerMid(merged) ==
    IF Len(merged) = 0 THEN None
    ELSE merged[(Len(merged) + 1) \div 2]

Oracle(a, b) == LowerMid(Sort(a \o b))

MaxLeft(x, y) ==
    IF x = None THEN y
    ELSE IF y = None THEN x
    ELSE IF x >= y THEN x ELSE y

VARIABLES a, b, lo, hi, result, pc
vars == <<a, b, lo, hi, result, pc>>

Init ==
    /\ \E ab \in SortedSeqs \X SortedSeqs :
         /\ IF Len(ab[1]) <= Len(ab[2])
            THEN a = ab[1] /\ b = ab[2]
            ELSE a = ab[2] /\ b = ab[1]
    /\ lo = 0
    /\ hi = Len(a)
    /\ result = None
    /\ pc = IF Len(a) + Len(b) = 0 THEN "done" ELSE "loop"

Step ==
    /\ pc = "loop"
    /\ lo <= hi
    /\ LET n == Len(a)
           m == Len(b)
           half == IF OffByOne THEN (n + m) \div 2 ELSE (n + m + 1) \div 2
           i == (lo + hi) \div 2
           j == half - i
           left_a == IF i > 0 /\ i <= n THEN a[i] ELSE None
           left_b == IF j > 0 /\ j <= m THEN b[j] ELSE None
           right_a == IF i >= 0 /\ i < n THEN a[i + 1] ELSE None
           right_b == IF j >= 0 /\ j < m THEN b[j + 1] ELSE None
           ok == /\ (left_a = None \/ right_b = None \/ left_a <= right_b)
                 /\ (left_b = None \/ right_a = None \/ left_b <= right_a)
       IN /\ result' = IF ok THEN MaxLeft(left_a, left_b) ELSE result
          /\ pc' = IF ok THEN "done" ELSE "loop"
          /\ IF ok
             THEN UNCHANGED <<lo, hi>>
             ELSE IF left_a /= None /\ right_b /= None /\ left_a > right_b
                  THEN /\ hi' = i - 1
                       /\ UNCHANGED <<lo>>
                  ELSE /\ lo' = i + 1
                       /\ UNCHANGED <<hi>>
          /\ UNCHANGED <<a, b>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in SortedSeqs
    /\ b \in SortedSeqs
    /\ lo \in 0..Len(a) + 1
    /\ hi \in -1..Len(a)
    /\ result \in Vals \cup {None}
    /\ pc \in {"loop", "done"}

FinalCorrect == pc = "done" => result = Oracle(a, b)

Terminates == <>(pc = "done")
=============================================================================
