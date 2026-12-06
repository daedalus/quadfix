----------------------------- MODULE MaxSubarray -----------------------------
(***************************************************************************)
(* subarray_kadane from library.toml (int path) as a state machine,        *)
(* checked against the `max_subarray` specification on every input of      *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   best = None; run = 0                                                  *)
(*   for x in a:                                                           *)
(*       run = (run if run > 0 else 0) + x                                 *)
(*       if best is None or run > best: best = run                         *)
(*   return 0 if best is None else best                                    *)
(*                                                                         *)
(* None is modelled by the flag `have`.                                    *)
(*                                                                         *)
(* Empty = FALSE is subarray_kadane.                                       *)
(* Empty = TRUE  is subarray_empty_decoy: best starts at 0, so the empty   *)
(* subarray wins on an all-negative list (MaxSubarray_decoy.cfg).          *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Empty

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -2..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _, _)
Sum(a, p, q) == IF p > q THEN 0 ELSE a[p] + Sum(a, p + 1, q)

\* oracle_max_subarray over a[1..m]: the largest sum of a non-empty run; 0 if m = 0.
Oracle(a, m) ==
    IF m = 0 THEN 0
    ELSE LET S == UNION { { Sum(a, p, q) : q \in p..m } : p \in 1..m }
         IN CHOOSE v \in S : \A w \in S : w <= v

\* the largest sum of a run that ends at a[m] (m >= 1)
EndingAt(a, m) ==
    LET S == { Sum(a, p, m) : p \in 1..m }
    IN CHOOSE v \in S : \A w \in S : w <= v

VARIABLES a, i, have, run, best
vars == <<a, i, have, run, best>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ have = Empty
    /\ run = 0
    /\ best = 0

Step ==
    /\ i <= Len(a)
    /\ LET r == (IF run > 0 THEN run ELSE 0) + a[i]
       IN /\ run' = r
          /\ IF ~have \/ r > best
             THEN best' = r /\ have' = TRUE
             ELSE UNCHANGED <<best, have>>
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ have \in BOOLEAN

\* best is the answer for the prefix scanned so far.
BestIsOracle == best = Oracle(a, i - 1)

\* run is the best run ending at the last scanned element.
RunIsEnding == i > 1 => run = EndingAt(a, i - 1)

FinalCorrect == i > Len(a) => best = Oracle(a, Len(a))

Terminates == <>(i > Len(a))
=============================================================================
