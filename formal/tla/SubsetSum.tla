------------------------------ MODULE SubsetSum ------------------------------
(***************************************************************************)
(* subset_sum_dp from library.toml as a state machine, checked against     *)
(* the `subset_sum` specification (oracle_is_sum_subset) on the fixed      *)
(* array <<A1, A2, A3>> and every required sum in 0..12.                    *)
(*                                                                         *)
(*   bits = {0}                                                            *)
(*   for x in a[:i]: bits = bits UNION {s + x : s in bits, s + x <= 12}     *)
(*   result = required_sum in bits                                         *)
(*                                                                         *)
(* Each array entry is a scalar constant (the cfg parser rejects sequence  *)
(* literals). The Python bitset update uses the previous bits value, so    *)
(* each step here reads the old reach array throughout.                    *)
(*                                                                         *)
(* Greedy = TRUE is subset_sum_greedy_decoy (largest-first fit):            *)
(* FinalCorrect then checks the greedy answer against the oracle instead   *)
(* of the DP result. With <<6, 5, 5>> and required sum 10 the greedy takes *)
(* 6 and strands 4: False, the oracle is True (5 + 5). TLC should report   *)
(* a violation (SubsetSum_decoy.cfg).                                      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS A1, A2, A3, Greedy

Aval(i) == CASE i = 0 -> A1 [] i = 1 -> A2 [] i = 2 -> A3 [] OTHER -> 0

RECURSIVE SumOf(_)
SumOf(S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN Aval(x) + SumOf(S \ {x})

\* some subset of the first i elements sums to s
CanSum(i, s) == \E S \in SUBSET (0..i - 1) : SumOf(S) = s

OracleSum(tt) == CanSum(3, tt)

\* largest-first greedy fit over the elements not yet considered
RECURSIVE GreedyFrom(_, _)
GreedyFrom(rem, S) ==
    IF S = {}
    THEN rem = 0
    ELSE LET m == CHOOSE i \in S : \A j \in S : Aval(i) >= Aval(j)
         IN IF Aval(m) <= rem
            THEN GreedyFrom(rem - Aval(m), S \ {m})
            ELSE GreedyFrom(rem, S \ {m})

VARIABLES tt, i, reach, result, pc
vars == <<tt, i, reach, result, pc>>

Init ==
    /\ tt \in 0..12
    /\ i = 0
    /\ reach = [s \in 0..12 |-> IF s = 0 THEN 1 ELSE 0]
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < 3
       THEN /\ reach' = [s \in 0..12 |->
                 IF reach[s] = 1 \/ (s >= Aval(i) /\ reach[s - Aval(i)] = 1)
                 THEN 1 ELSE 0]
            /\ i' = i + 1
            /\ UNCHANGED <<tt, result, pc>>
       ELSE /\ pc' = "done"
            /\ result' = reach[tt]
            /\ UNCHANGED <<tt, i, reach>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ tt \in 0..12
    /\ i \in 0..3
    /\ reach \in [0..12 -> {0, 1}]
    /\ result \in {0, 1}
    /\ pc \in {"run", "done"}

\* the marked sums are exactly the subset sums of the elements seen so far
ReachExact == \A s \in 0..12 : (reach[s] = 1) = CanSum(i, s)

\* Same answer as the oracle; under Greedy the greedy answer must match too.
FinalCorrect ==
    pc = "done" =>
        IF Greedy
        THEN GreedyFrom(tt, {0, 1, 2}) = OracleSum(tt)
        ELSE result = IF OracleSum(tt) THEN 1 ELSE 0

\* The element counter never passes the array.
Bounded == i <= 3

Terminates == <>(pc = "done")
=============================================================================
