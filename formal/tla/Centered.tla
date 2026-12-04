------------------------------- MODULE Centered -------------------------------
(***************************************************************************)
(* center_hoisted from library.toml as a state machine, checked against    *)
(* the `centered` specification on every list of length <= MaxLen over     *)
(* Vals.                                                                   *)
(*                                                                         *)
(*   if not a: return []                                                   *)
(*   mean = sum(a) / len(a)                                                *)
(*   return [x - mean for x in a]                                          *)
(*                                                                         *)
(* Integers only: x - total / n is kept exact as the fraction              *)
(* (n * x - total) / n, compared by numerator over the common n. Float     *)
(* rounding is out of scope here: both sides call the same sum(), which    *)
(* the Python spec checks. Running = TRUE is center_running_decoy: the     *)
(* mean of the prefix seen so far (Centered_decoy.cfg).                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Running

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _)
Sum(a, m) == IF m = 0 THEN 0 ELSE Sum(a, m - 1) + a[m]

\* oracle_centered: x - sum(a) / len(a), as the fraction <<num, den>>.
Oracle(a, m) == <<Len(a) * a[m] - Sum(a, Len(a)), Len(a)>>
Same(p, q) == p[1] * q[2] = q[1] * p[2]

VARIABLES a, i, total, out
vars == <<a, i, total, out>>

\* mean = sum(a) / len(a): one pass before the loop.
Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ total = IF Running THEN 0 ELSE Sum(a, Len(a))
    /\ out = << >>

\* out.append(x - mean); the decoy divides the running total by i.
Step ==
    /\ i <= Len(a)
    /\ IF Running
       THEN /\ total' = total + a[i]
            /\ out' = Append(out, <<i * a[i] - (total + a[i]), i>>)
       ELSE /\ out' = Append(out, <<Len(a) * a[i] - total, Len(a)>>)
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
    /\ out \in Seq(Int \X Int)

\* The hoisted total never changes: it is the loop invariant that was
\* recomputed per element in center_rescan.
TotalHoisted == ~Running => total = Sum(a, Len(a))

ResultCorrect == \A m \in 1..Len(out) : Same(out[m], Oracle(a, m))

FinalCorrect == i > Len(a) => Len(out) = Len(a) /\ ResultCorrect

Terminates == <>(i > Len(a))
=============================================================================
