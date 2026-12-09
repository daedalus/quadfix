-------------------------- MODULE ActivitySelection -------------------------
(***************************************************************************)
(* activity_selection_greedy from library.toml as a state machine, checked *)
(* against the `activity_selection` specification (oracle_activity_       *)
(* selection). The scan below runs over Acts in the order given; the       *)
(* impl's sort by finish is the input order of the main cfg.               *)
(*                                                                         *)
(*   total = 0; last = 0                                                   *)
(*   for (s, f) in Acts[1..upto]:                                          *)
(*       if s >= last: total += 1; last = f                                *)
(*                                                                         *)
(* Each activity is a pair <<start, finish>> of scalar constants           *)
(* (the cfg parser rejects sequence literals). `upto` is how many of the   *)
(* activities the run considers. All starts are >= 0, so last = 0 admits   *)
(* the first activity.                                                     *)
(*                                                                         *)
(* The decoy cfg feeds the activities in start order (the earliest-start   *)
(* greedy): with <<0,10>>, <<1,2>>, <<3,4>> the scan takes the long        *)
(* activity and stops at 1, the oracle is 2.                               *)
(* TLC should report a violation (ActivitySelection_decoy.cfg).            *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS S1, F1, S2, F2, S3, F3

Acts == << <<S1, F1>>, <<S2, F2>>, <<S3, F3>> >>
Sof(i) == Acts[i][1]
Fof(i) == Acts[i][2]

\* oracle_activity_selection: biggest pairwise non-overlapping subset of 1..u
PairsOK(S) ==
    \A x \in S : \A y \in S : x < y => (Fof(x) <= Sof(y) \/ Fof(y) <= Sof(x))
Oracle(u) ==
    LET subs == {S \in SUBSET (1..u) : PairsOK(S)}
        sizes == {Cardinality(S) : S \in subs}
    IN CHOOSE m \in sizes : \A z \in sizes : m >= z

\* the scan's count over activities i..u with the given last finish
RECURSIVE GF(_, _, _)
GF(i, u, last) ==
    IF i > u THEN 0
    ELSE IF Sof(i) >= last THEN 1 + GF(i + 1, u, Fof(i))
         ELSE GF(i + 1, u, last)

VARIABLES upto, i, count, last, pc
vars == <<upto, i, count, last, pc>>

Init ==
    /\ upto \in 0..3
    /\ i = 1
    /\ count = 0
    /\ last = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i <= upto
       THEN /\ IF Sof(i) >= last
               THEN /\ count' = count + 1
                    /\ last' = Fof(i)
               ELSE /\ UNCHANGED <<count, last>>
            /\ i' = i + 1
            /\ UNCHANGED <<upto, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<upto, i, count, last>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ upto \in 0..3
    /\ i \in 1..4
    /\ count \in 0..3
    /\ last \in Nat
    /\ pc \in {"run", "done"}

\* the count so far is the scan over the activities already passed
CountCorrect == count = GF(1, i - 1, 0)

\* Same count as the oracle over the considered activities.
FinalCorrect == pc = "done" => count = Oracle(upto)

\* The scan never passes the last considered activity.
Bounded == i <= upto + 1

Terminates == <>(pc = "done")
=============================================================================
