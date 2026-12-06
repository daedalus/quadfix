----------------------------- MODULE Normalized -----------------------------
(***************************************************************************)
(* norm_hoisted from library.toml as a state machine, checked against the  *)
(* `normalized` specification on every list of length <= MaxLen over Vals  *)
(* whose sum is nonzero (a zero sum raises ZeroDivisionError in the        *)
(* oracle and in the hoisted code alike; the Python tests cover it).       *)
(*                                                                         *)
(*   total = sum(a)                                                        *)
(*   return [x / total for x in a]                                         *)
(*                                                                         *)
(* Integers only: x / total is kept exact as the fraction <<x, total>>,    *)
(* compared by cross-multiplication. Float rounding is out of scope here:  *)
(* both sides call the same sum(), which the Python spec checks.           *)
(* Running = TRUE is norm_running_decoy: it divides by the total of the    *)
(* prefix seen so far (Normalized_decoy.cfg).                              *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Running

RECURSIVE Sum(_, _)
Sum(a, m) == IF m = 0 THEN 0 ELSE Sum(a, m - 1) + a[m]

Inputs == { s \in UNION { [1..n -> Vals] : n \in 0..MaxLen } : s = << >> \/ Sum(s, Len(s)) # 0 }

\* oracle_normalized: x / sum(a), as the fraction <<num, den>>.
Oracle(a, m) == <<a[m], Sum(a, Len(a))>>
Same(p, q) == p[1] * q[2] = q[1] * p[2]

VARIABLES a, i, total, out
vars == <<a, i, total, out>>

\* total = sum(a): one pass before the loop.
Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ total = IF Running THEN 0 ELSE Sum(a, Len(a))
    /\ out = << >>

\* out.append(x / total); the decoy divides by the running total.
Step ==
    /\ i <= Len(a)
    /\ IF Running
       THEN /\ total' = total + a[i]
            /\ out' = Append(out, <<a[i], total + a[i]>>)
       ELSE /\ out' = Append(out, <<a[i], total>>)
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

\* The hoisted total never changes: the loop invariant that norm_rescan
\* recomputed per element.
TotalHoisted == ~Running => total = Sum(a, Len(a))

ResultCorrect == \A m \in 1..Len(out) : Same(out[m], Oracle(a, m))

FinalCorrect == i > Len(a) => Len(out) = Len(a) /\ ResultCorrect

Terminates == <>(i > Len(a))
=============================================================================
