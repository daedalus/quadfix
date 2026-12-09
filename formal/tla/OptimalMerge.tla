--------------------------- MODULE OptimalMerge ---------------------------
(***************************************************************************)
(* optimal_merge_cost_heap from library.toml as a state machine, checked   *)
(* against the `optimal_merge_cost` specification                          *)
(* (oracle_optimal_merge_cost) on the fixed sorted triple <<A1, A2, A3>>   *)
(* of file sizes.                                                          *)
(*                                                                         *)
(*   while more than one size remains:                                     *)
(*       m = two smallest sizes summed; cost += m;                         *)
(*       put m back among the remaining sizes                              *)
(*   result = cost                                                         *)
(*                                                                         *)
(* The state keeps the remaining sizes as a sorted triple (s0 <= s1 <= s2) *)
(* with n of them active; each size is a scalar constant (the cfg parser   *)
(* rejects sequence literals). Merging the two smallest is optimal         *)
(* (Huffman): the model checks the accumulated cost against the minimum    *)
(* over the three choices of first merge, the remaining merges then being  *)
(* forced.                                                                 *)
(*                                                                         *)
(* InOrder = TRUE is optimal_merge_cost_in_order_decoy (merge neighbouring *)
(* pairs in the given order): FinalCorrect then checks that value against  *)
(* the oracle. With <<2, 3, 1>> the in-order merges cost (2+3) + 6 = 11,   *)
(* the oracle is 9 (merge 1+2 first). TLC should report a violation        *)
(* (OptimalMerge_decoy.cfg).                                               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS A1, A2, A3, InOrder

Total == A1 + A2 + A3

Min2(x, y) == IF x <= y THEN x ELSE y

\* min over the three choices of first merge, plus the forced final merge
OracleCost == Total + Min2(A1 + A2, Min2(A1 + A3, A2 + A3))

\* merge the first two in the given order, then with the last: (A1+A2)+Total
InOrderCost == (A1 + A2) + Total

VARIABLES n, s0, s1, s2, cost, result, pc
vars == <<n, s0, s1, s2, cost, result, pc>>

Init ==
    /\ n = 3
    /\ s0 = A1
    /\ s1 = A2
    /\ s2 = A3
    /\ cost = 0
    /\ result = 0
    /\ pc = "run"

MergeStep ==
    LET m == s0 + s1
    IN IF n = 3
       THEN /\ s0' = IF m <= s2 THEN m ELSE s2
            /\ s1' = IF m <= s2 THEN s2 ELSE m
            /\ s2' = s1'
            /\ n' = 2
            /\ cost' = cost + m
            /\ UNCHANGED <<result, pc>>
       ELSE /\ s0' = m
            /\ s1' = m
            /\ s2' = m
            /\ n' = 1
            /\ cost' = cost + m
            /\ UNCHANGED <<result, pc>>

Step ==
    /\ pc = "run"
    /\ IF n <= 1
       THEN /\ pc' = "done"
            /\ result' = cost
            /\ UNCHANGED <<n, s0, s1, s2, cost>>
       ELSE MergeStep

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..3
    /\ s0 \in 0..12
    /\ s1 \in 0..12
    /\ s2 \in 0..12
    /\ cost \in 0..30
    /\ result \in 0..30
    /\ pc \in {"run", "done"}

\* the active sizes stay sorted, so s0 and s1 are the two smallest
SortedActive ==
    /\ (n >= 2 => s0 <= s1)
    /\ (n = 3 => s1 <= s2)

\* Same cost as the oracle; under InOrder the in-order value must match too.
FinalCorrect ==
    pc = "done" =>
        IF InOrder
        THEN InOrderCost = OracleCost
        ELSE result = OracleCost

\* The active count never grows past the initial files.
Bounded == n <= 3

Terminates == <>(pc = "done")
=============================================================================
