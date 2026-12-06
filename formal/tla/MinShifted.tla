----------------------------- MODULE MinShifted -----------------------------
(*************************************************************************)
(* minshift_hoisted from library.toml as a state machine, checked        *)
(* against the `min_shifted` specification on every list of length <=    *)
(* MaxLen over Vals.                                                     *)
(*                                                                       *)
(*   if not a: return []                                                 *)
(*   low = min(a)                                                        *)
(*   return [x - low for x in a]                                         *)
(*                                                                       *)
(* min([]) raises, so the guard `if not a` returns [] first. Integers    *)
(* only; float rounding is out of scope here (the Python spec checks     *)
(* it). Running = TRUE is minshift_running_decoy: it subtracts the       *)
(* minimum of the prefix seen so far (MinShifted_decoy.cfg).             *)
(*************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Running

\* Min of a[1..m], for m >= 1.
Ext(a, m) ==
    CHOOSE v \in {a[j] : j \in 1..m} : \A j \in 1..m : v <= a[j]

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_min_shifted: x - min(a), an integer
Oracle(a, m) == a[m] - Ext(a, Len(a))
Same(p, q) == p = q

VARIABLES a, i, total, out
vars == <<a, i, total, out>>

\* low = min(a): one pass before the loop (skipped for an empty a).
Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ total = IF Running \/ a = << >> THEN 0 ELSE Ext(a, Len(a))
    /\ out = << >>

\* out.append(...); the decoy uses the minimum of the prefix seen so far.
Step ==
    /\ i <= Len(a)
    /\ IF Running
       THEN /\ total' = IF i = 1 \/ a[i] < total THEN a[i] ELSE total
            /\ out' = Append(out, a[i] - (IF i = 1 \/ a[i] < total THEN a[i] ELSE total))
       ELSE /\ out' = Append(out, a[i] - total)
            /\ UNCHANGED total
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ out \in Seq(Int)

\* The hoisted value never changes: the loop invariant that the rescan
\* version recomputed per element.
Hoisted == (~Running /\ a # << >>) => total = Ext(a, Len(a))

ResultCorrect == \A m \in 1..Len(out) : Same(out[m], Oracle(a, m))

FinalCorrect == i > Len(a) => Len(out) = Len(a) /\ ResultCorrect

Terminates == <>(i > Len(a))
=============================================================================
