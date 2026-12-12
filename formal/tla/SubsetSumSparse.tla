---------------------------- MODULE SubsetSumSparse ----------------------------
(***************************************************************************)
(* subset_sum_mitm (and, at H = 3, subset_sum_sparse) from library.toml as *)
(* a state machine, checked against the `subset_sum` specification on the  *)
(* fixed array <<A1, A2, A3>> and every required sum in 0..12.             *)
(*                                                                         *)
(*   left, right = {0}                                                     *)
(*   for each x: add {s + x : s in side, s + x <= 12} to its side          *)
(*               (first H elements to left, the rest to right)             *)
(*   result = \E s in left : required_sum - s in right                     *)
(*                                                                         *)
(* H = 3 puts every element on the left: the single sparse set.            *)
(*                                                                         *)
(* DropEmpty = TRUE is subset_sum_mitm_nonempty_decoy (right loses 0):     *)
(* a sum reached by the left half alone is missed (SubsetSumSparse_decoy). *)
(* Reuse = TRUE is subset_sum_sparse_reuse_decoy (an element may repeat):  *)
(* <<2>> reaches 4 (SubsetSumSparse_reuse_decoy). TLC should report a      *)
(* FinalCorrect or SideExact violation for each.                           *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS A1, A2, A3, H, DropEmpty, Reuse

Aval(i) == CASE i = 0 -> A1 [] i = 1 -> A2 [] i = 2 -> A3 [] OTHER -> 0

RECURSIVE SumOf(_)
SumOf(S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN Aval(x) + SumOf(S \ {x})

\* sums <= 12 of subsets of the index set T
Sums(T) == {v \in 0..12 : \E S \in SUBSET T : SumOf(S) = v}

OracleSum(tt) == tt \in Sums(0..2)

Lo(a, b) == IF a < b THEN a..(b - 1) ELSE {}

VARIABLES tt, i, left, right, result, pc
vars == <<tt, i, left, right, result, pc>>

Grow(side, x) ==
    IF Reuse
    THEN side \cup ({s + k * x : s \in side, k \in 1..12} \cap 0..12)
    ELSE side \cup ({s + x : s \in side} \cap 0..12)

Init ==
    /\ tt \in 0..12
    /\ i = 0
    /\ left = {0}
    /\ right = {0}
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < 3
       THEN /\ IF i < H
               THEN /\ left' = Grow(left, Aval(i)) /\ UNCHANGED right
               ELSE /\ right' = Grow(right, Aval(i)) /\ UNCHANGED left
            /\ i' = i + 1
            /\ UNCHANGED <<tt, result, pc>>
       ELSE /\ pc' = "done"
            /\ result' = IF \E s \in left :
                              (tt - s) \in (IF DropEmpty THEN right \ {0} ELSE right)
                         THEN 1 ELSE 0
            /\ UNCHANGED <<tt, i, left, right>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ tt \in 0..12
    /\ i \in 0..3
    /\ left \subseteq 0..12
    /\ right \subseteq 0..12
    /\ result \in {0, 1}
    /\ pc \in {"run", "done"}

\* each side holds exactly the subset sums of the elements it has seen
SideExact ==
    /\ left = Sums(Lo(0, IF i < H THEN i ELSE H))
    /\ right = Sums(Lo(H, i))

\* Same answer as the oracle.
FinalCorrect ==
    pc = "done" => result = IF OracleSum(tt) THEN 1 ELSE 0

\* The element counter never passes the array.
Bounded == i <= 3

Terminates == <>(pc = "done")
=============================================================================
