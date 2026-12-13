------------------------------ MODULE ThreeSum --------------------------------
(***************************************************************************)
(* three_sum_sorted from library.toml as a state machine, checked against  *)
(* the `three_sum` specification (oracle_three_sum) on the fixed list      *)
(* <<A1, A2, A3, A4>> over its distinct sorted values, the triple summing    *)
(* to Target (0 in the library; the cfg parser rejects negative constants,  *)
(* so non-negative values reach the zero target only as T, T, T).           *)
(*                                                                         *)
(*   values = sorted(set(a))                                                *)
(*   for i, x in values:                                                    *)
(*       lo, hi = i, len(values) - 1                                        *)
(*       while lo <= hi: advance one pointer on the total; at total = 0     *)
(*           emit (x, y, z) when the counts allow the triple                *)
(*                                                                         *)
(* The count guard: a value triple needs one position per member, so        *)
(* (x, y, z) is realizable iff count(x) >= 1 + (x = y) + (x = z) and       *)
(* count(y) >= 1 + (y = z) when y != x.                                      *)
(*                                                                         *)
(* Dup = TRUE is three_sum_dup_decoy (no deduplication): every matching     *)
(* position pair emits again, so <<T, T, T, T>> reports (T, T, T) twice.    *)
(* TLC should report a FinalCorrect violation (ThreeSum_decoy.cfg).         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS Dup, Target, A1, A2, A3, A4

List == <<A1, A2, A3, A4>>
Count(v) == Cardinality({i \in 1..4 : List[i] = v})
Values == {List[i] : i \in 1..4}
NV == Cardinality(Values)
\* value at sorted position p (1-based) of the distinct values
ValAt(p) == CHOOSE v \in Values : Cardinality({w \in Values : w < v}) = p - 1

\* oracle_three_sum: distinct value triples x <= y <= z, three distinct
\* positions, summing to 0
OracleTriples ==
    {<<x, y, z>> \in (Values \X Values \X Values) :
        /\ x <= y /\ y <= z
        /\ x + y + z = Target
        /\ Count(x) >= IF x = y THEN IF x = z THEN 3 ELSE 2 ELSE IF x = z THEN 2 ELSE 1
        /\ (y = x \/ Count(y) >= IF y = z THEN 2 ELSE 1)}

VARIABLES x_i, lo, hi, out, pc
vars == <<x_i, lo, hi, out, pc>>

\* the value triple the current (x_i, lo, hi) state points at
Cur == <<ValAt(x_i), ValAt(lo), ValAt(hi)>>
CurSum == Cur[1] + Cur[2] + Cur[3]

\* the count guard of the library form
Realizable ==
    /\ Count(Cur[1]) >= IF Cur[1] = Cur[2]
                          THEN IF Cur[1] = Cur[3] THEN 3 ELSE 2
                          ELSE IF Cur[1] = Cur[3] THEN 2 ELSE 1
    /\ (Cur[2] = Cur[1] \/ Count(Cur[2]) >= IF Cur[2] = Cur[3] THEN 2 ELSE 1)

Init ==
    /\ x_i = 1
    /\ lo = x_i
    /\ hi = NV
    /\ out = <<>>
    /\ pc = "scan"

Step ==
    /\ pc = "scan"
    /\ IF lo > hi
       THEN IF x_i = NV
            THEN /\ pc' = "done" /\ UNCHANGED <<x_i, lo, hi, out>>
            ELSE /\ x_i' = x_i + 1 /\ lo' = x_i + 1 /\ hi' = NV
                 /\ UNCHANGED <<out, pc>>
       ELSE IF CurSum < Target
            THEN /\ lo' = lo + 1 /\ UNCHANGED <<x_i, hi, out, pc>>
            ELSE IF CurSum > Target
            THEN /\ hi' = hi - 1 /\ UNCHANGED <<x_i, lo, out, pc>>
            ELSE /\ out' =
                     IF Realizable
                     THEN out \o (IF Dup THEN <<Cur, Cur>> ELSE <<Cur>>)
                     ELSE out
                 /\ lo' = lo + 1 /\ hi' = hi - 1
                 /\ UNCHANGED <<x_i, pc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ x_i \in 1..NV
    /\ lo \in 1..NV + 1
    /\ hi \in 0..NV
    /\ out \in Seq(Values \X Values \X Values)
    /\ pc \in {"scan", "done"}

\* every emitted triple sums to 0 and is sorted
EmittedCorrect ==
    \A t \in {out[i] : i \in 1..Len(out)} :
        t[1] <= t[2] /\ t[2] <= t[3] /\ t[1] + t[2] + t[3] = Target

\* the distinct triples of the output are exactly the oracle's; under Dup
\* the decoy keeps the repeats that the input's positions produce
FinalCorrect ==
    pc = "done" =>
        /\ {out[i] : i \in 1..Len(out)} = OracleTriples
        /\ Len(out) = Cardinality(OracleTriples)

\* the pointers never cross backwards
Bounded == lo <= hi + 2

Terminates == <>(pc = "done")
=============================================================================
