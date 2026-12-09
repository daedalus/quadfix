-------------------------- MODULE MaxNonAdjacent --------------------------
(***************************************************************************)
(* max_non_adjacent_sum_pair from library.toml as a state machine,         *)
(* checked against the `max_non_adjacent_sum` specification                *)
(* (oracle_max_non_adjacent_sum) on every prefix length upto = 1..3 of    *)
(* the fixed array <<A1, A2, A3>>.                                         *)
(*                                                                         *)
(*   incl = 0; excl = 0                                                    *)
(*   for v in a[:upto]:                                                    *)
(*       incl, excl = excl + v, max(incl, excl)                            *)
(*   result = max(incl, excl)                                              *)
(*                                                                         *)
(* incl is the best non-adjacent sum over the processed prefix ending      *)
(* with the last element taken, excl the best with it skipped. Each array  *)
(* entry is a scalar constant (the cfg parser rejects sequence literals).  *)
(*                                                                         *)
(* Greedy = TRUE is max_non_adjacent_sum_greedy_decoy: FinalCorrect then   *)
(* checks the largest-first greedy value instead of the pair result.       *)
(* With <<5, 9, 6>> the greedy takes 9 and blocks both neighbours: 9,      *)
(* the oracle is 5 + 6 = 11. TLC should report a violation                 *)
(* (MaxNonAdjacent_decoy.cfg).                                             *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS A1, A2, A3, Greedy

Aval(i) == CASE i = 0 -> A1 [] i = 1 -> A2 [] i = 2 -> A3 [] OTHER -> 0

RECURSIVE SumOf(_)
SumOf(S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN Aval(x) + SumOf(S \ {x})

\* oracle: best sum over subsets of 0..u-1 with no two adjacent
OracleMax(u) ==
    LET subs == {S \in SUBSET (0..u - 1) : \A x \in S : x + 1 \notin S}
        sums == {SumOf(S) : S \in subs}
    IN CHOOSE m \in sums : \A z \in sums : m >= z

\* largest-first greedy value over 0..u-1 (ties by smallest index, as in
\* Python's stable sort): take the first pick, then every later pick that
\* is neither neighbour to a taken index and positive. For u <= 3 at most
\* one further pick can follow the first, so the rest sum is direct.
GreedyVal(u) ==
    LET i0 == CHOOSE i \in 0..u - 1 :
                \A j \in 0..u - 1 : Aval(i) > Aval(j) \/ (Aval(i) = Aval(j) /\ i <= j)
        rest == {j \in 0..u - 1 : j # i0 /\ j + 1 # i0 /\ i0 + 1 # j /\ Aval(j) > 0}
    IN (IF Aval(i0) > 0 THEN Aval(i0) ELSE 0) + SumOf(rest)

\* the pair sweep after k elements, as <<incl, excl>>
RECURSIVE PairUpTo(_)
PairUpTo(k) ==
    IF k = 0 THEN <<0, 0>>
    ELSE LET p == PairUpTo(k - 1)
         IN <<p[2] + Aval(k - 1), IF p[1] >= p[2] THEN p[1] ELSE p[2]>>

VARIABLES upto, i, incl, excl, result, pc
vars == <<upto, i, incl, excl, result, pc>>

Init ==
    /\ upto \in 1..3
    /\ i = 0
    /\ incl = 0
    /\ excl = 0
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < upto
       THEN /\ incl' = excl + Aval(i)
            /\ excl' = IF incl >= excl THEN incl ELSE excl
            /\ i' = i + 1
            /\ UNCHANGED <<upto, result, pc>>
       ELSE /\ pc' = "done"
            /\ result' = IF incl >= excl THEN incl ELSE excl
            /\ UNCHANGED <<upto, i, incl, excl>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ upto \in 1..3
    /\ i \in 0..3
    /\ incl \in -20..30
    /\ excl \in -20..30
    /\ result \in -20..30
    /\ pc \in {"run", "done"}

\* the running pair is the sweep over the elements processed so far
PrefixPair == <<incl, excl>> = PairUpTo(i)

\* Same value as the oracle; under Greedy the greedy value must match too.
FinalCorrect ==
    pc = "done" =>
        IF Greedy
        THEN GreedyVal(upto) = OracleMax(upto)
        ELSE result = OracleMax(upto)

\* The counter never passes the considered prefix.
Bounded == i <= upto

Terminates == <>(pc = "done")
=============================================================================
