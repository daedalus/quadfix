----------------------------- MODULE SuffixMax ------------------------------
(***************************************************************************)
(* smax_running from library.toml as a state machine, checked against the  *)
(* `suffix_max` specification on every input of length <= MaxLen over      *)
(* Vals.                                                                   *)
(*                                                                         *)
(*   best = None; result = []                                              *)
(*   for i in range(len(a) - 1, -1, -1):                                   *)
(*       if best is None or a[i] >= best:                                  *)
(*           best = a[i]                                                   *)
(*       result.append(best)                                               *)
(*   result.reverse()                                                      *)
(*                                                                         *)
(* None is modelled by the flag `have`. Forward = TRUE is                  *)
(* smax_forward_decoy: it scans from the left and never reverses, so it    *)
(* returns the prefix maximum (SuffixMax_decoy.cfg).                       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Forward

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Rev(_)
Rev(s) == IF s = << >> THEN << >> ELSE Rev(Tail(s)) \o <<Head(s)>>

\* oracle_suffix_max: the m-th output is max(a[m..n]).
Oracle(a, m) ==
    CHOOSE v \in {a[j] : j \in m..Len(a)} : \A j \in m..Len(a) : a[j] <= v

VARIABLES a, i, have, best, result, pc
vars == <<a, i, have, best, result, pc>>

Init ==
    /\ a \in Inputs
    /\ i = IF Forward THEN 1 ELSE Len(a)
    /\ have = FALSE
    /\ best = 0
    /\ result = << >>
    /\ pc = "scan"

\* One loop iteration, right to left (left to right in the decoy).
Step ==
    /\ pc = "scan"
    /\ ~(IF Forward THEN i > Len(a) ELSE i < 1)
    /\ LET b == IF ~have \/ (IF Forward THEN a[i] > best ELSE a[i] >= best)
                 THEN a[i] ELSE best
       IN /\ best' = b
          /\ result' = Append(result, b)
    /\ have' = TRUE
    /\ i' = IF Forward THEN i + 1 ELSE i - 1
    /\ UNCHANGED <<a, pc>>

\* The scan is over: result.reverse() (the decoy has no such line).
Finish ==
    /\ pc = "scan"
    /\ IF Forward THEN i > Len(a) ELSE i < 1
    /\ pc' = "done"
    /\ result' = IF Forward THEN result ELSE Rev(result)
    /\ UNCHANGED <<a, i, have, best>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 0..(MaxLen + 1)
    /\ have \in BOOLEAN
    /\ best \in Vals \cup {0}
    /\ result \in Seq(Vals)
    /\ pc \in {"scan", "done"}

FinalCorrect ==
    pc = "done" => /\ Len(result) = Len(a)
                   /\ \A m \in 1..Len(a) : result[m] = Oracle(a, m)

\* While scanning right to left, best is the maximum of the suffix seen so far.
BestIsMax ==
    (~Forward /\ pc = "scan" /\ i < Len(a)) => best = Oracle(a, i + 1)

Terminates == <>(pc = "done")
=============================================================================
