------------------------------ MODULE PrefixMin ------------------------------
(***************************************************************************)
(* pmin_running from library.toml as a state machine, checked against the*)
(* `prefix_min` specification on every input of length <= MaxLen over    *)
(* Vals.                                                                 *)
(*                                                                       *)
(*   def pmin_running(a):                                                *)
(*       best = None; result = []                                        *)
(*       for x in a:                                                     *)
(*           if best is None or x < best:                                *)
(*               best = x                                                *)
(*           result.append(best)                                         *)
(*       return result                                                   *)
(*                                                                       *)
(* None is modelled by the flag `have` (best is valid once have = TRUE). *)
(*                                                                       *)
(* Zero = FALSE is pmin_running.                                         *)
(* Zero = TRUE  is pmin_zero_decoy: best starts at the sentinel 0 instead*)
(* of None, wrong when every value is positive (PrefixMin_decoy.cfg).    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Zero

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_prefix_min: the m-th output is min(a[1..m]).
Oracle(a, m) ==
    CHOOSE v \in {a[j] : j \in 1..m} : \A j \in 1..m : v <= a[j]

VARIABLES a, i, have, best, result
vars == <<a, i, have, best, result>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ have = Zero
    /\ best = 0
    /\ result = << >>

\* One loop iteration: update best, append it.
Step ==
    /\ i <= Len(a)
    /\ LET b == IF ~have \/ a[i] < best THEN a[i] ELSE best
       IN /\ best' = b
          /\ result' = Append(result, b)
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

\* best is the minimum of the prefix scanned so far.
BestIsMin ==
    /\ have = (Zero \/ i > 1)
    /\ (have /\ ~Zero) => best = Oracle(a, i - 1)

Terminates == <>(i > Len(a))
=============================================================================
