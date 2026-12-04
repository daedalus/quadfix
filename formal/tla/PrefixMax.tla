------------------------------ MODULE PrefixMax ------------------------------
(***************************************************************************)
(* pmax_running from library.toml as a state machine, checked against the  *)
(* `prefix_max` specification on every input of length <= MaxLen over     *)
(* Vals.                                                                   *)
(*                                                                         *)
(*   def pmax_running(a):                                                  *)
(*       best = None; result = []                                          *)
(*       for x in a:                                                       *)
(*           if best is None or x > best:                                  *)
(*               best = x                                                  *)
(*           result.append(best)                                           *)
(*       return result                                                     *)
(*                                                                         *)
(* None is modelled by the flag `have` (best is valid once have = TRUE).   *)
(*                                                                         *)
(* Identity = FALSE is pmax_running.                                       *)
(* Identity = TRUE  is pmax_identity_decoy (list(a)): it appends x, not   *)
(* best (PrefixMax_decoy.cfg).                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Identity

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_prefix_max: the m-th output is max(a[1..m]).
Oracle(a, m) ==
    CHOOSE v \in {a[j] : j \in 1..m} : \A j \in 1..m : a[j] <= v

VARIABLES a, i, have, best, result
vars == <<a, i, have, best, result>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ have = FALSE
    /\ best = 0
    /\ result = << >>

\* One loop iteration: update best, append it (or x, in the decoy).
Step ==
    /\ i <= Len(a)
    /\ LET b == IF ~have \/ a[i] > best THEN a[i] ELSE best
       IN /\ best' = b
          /\ result' = Append(result, IF Identity THEN a[i] ELSE b)
    /\ have' = TRUE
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
    /\ best \in Vals \cup {0}
    /\ result \in Seq(Vals)

ResultCorrect == \A m \in 1..Len(result) : result[m] = Oracle(a, m)

FinalCorrect == i > Len(a) => Len(result) = Len(a) /\ ResultCorrect

\* best is the maximum of the prefix scanned so far.
BestIsMax ==
    /\ have = (i > 1)
    /\ have => best = Oracle(a, i - 1)

Terminates == <>(i > Len(a))
=============================================================================
