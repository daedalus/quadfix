------------------------------ MODULE RodCutting ------------------------------
(***************************************************************************)
(* rod_cutting_dp from library.toml as a state machine, checked against    *)
(* the `rod_cutting` specification (oracle_rod_cutting) for every total   *)
(* length <= MaxN over the price constants P1..P4.                          *)
(*                                                                         *)
(*   best = [0] + [0] * MaxN                                               *)
(*   for total in 1..upto:                                                  *)
(*       best[total] = max(best[total - k] + P[k - 1] for k in 1..total)    *)
(*   result = best[upto]                                                    *)
(*                                                                         *)
(* best[total] holds the best revenue of a rod of that total length; the    *)
(* oracle enumerates every composition of the total.                        *)
(*                                                                         *)
(* Uncut = TRUE is rod_cutting_uncut_decoy (sell the whole rod at           *)
(* P[upto]): with P = <<1, 5, 8, 9>> and upto = 4 the decoy gives 9, the   *)
(* table 10 (two pieces of length 2). TLC should report a violation        *)
(* (RodCutting_decoy.cfg).                                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, Uncut, P1, P2, P3, P4

Price(k) == CASE k = 1 -> P1 [] k = 2 -> P2 [] k = 3 -> P3 [] k = 4 -> P4 [] OTHER -> 0

\* oracle_rod_cutting: max over compositions of total of the summed prices
RECURSIVE Best(_)
Best(total) ==
    IF total = 0 THEN 0
    ELSE LET cands ==
                 {Best(total - k) + Price(k) : k \in 1..total}
         IN IF cands = {} THEN 0
            ELSE CHOOSE m \in cands : \A y \in cands : m >= y

VARIABLES upto, i, best, pc
vars == <<upto, i, best, pc>>

Init ==
    /\ upto \in 0..MaxN
    /\ i = 0
    /\ best = [t \in 0..MaxN |-> 0]
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < upto
       THEN LET b == i + 1
                cands == {best[b - k] + Price(k) : k \in 1..b}
            IN /\ best' = [best EXCEPT ![b] = CHOOSE m \in cands : \A y \in cands : m >= y]
               /\ i' = b
               /\ UNCHANGED <<upto, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<i, upto, best>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ upto \in 0..MaxN
    /\ i \in 0..MaxN
    /\ best \in [0..MaxN -> 0..MaxN * (MaxN + 1)]
    /\ pc \in {"run", "done"}

\* Every filled entry is the oracle value for its total length.
TableCorrect == \A t \in 0..i : best[t] = Best(t)

\* Same revenue as the oracle; under Uncut the final answer is the whole rod.
FinalCorrect ==
    pc = "done" =>
        IF Uncut
        THEN Price(upto) = Best(upto)
        ELSE \A t \in 0..upto : best[t] = Best(t)

\* The counter never passes the stopping length.
Bounded == i <= upto

Terminates == <>(pc = "done")
=============================================================================
