----------------------------- MODULE MaxScaled ------------------------------
(*************************************************************************)
(* maxscale_hoisted from library.toml as a state machine, checked        *)
(* against the `max_scaled` specification on every list of length <=     *)
(* MaxLen over Vals.                                                     *)
(*                                                                       *)
(*   if not a: return []                                                 *)
(*   high = max(a)                                                       *)
(*   return [x / high for x in a]                                        *)
(*                                                                       *)
(* max([]) raises, so the guard `if not a` returns [] first. A zero      *)
(* maximum raises ZeroDivisionError in the oracle and the hoisted code   *)
(* alike (the Python tests cover it), so the inputs keep it nonzero. x   *)
(* / high is kept as the fraction <<x, high>>, compared by cross-        *)
(* multiplication; float rounding is out of scope here. Running = TRUE   *)
(* is maxscale_running_decoy: it divides by the maximum of the prefix    *)
(* seen so far (MaxScaled_decoy.cfg).                                    *)
(*************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Running

\* Max of a[1..m], for m >= 1.
Ext(a, m) ==
    CHOOSE v \in {a[j] : j \in 1..m} : \A j \in 1..m : a[j] <= v

Inputs == { s \in UNION { [1..n -> Vals] : n \in 0..MaxLen } : s = << >> \/ Ext(s, Len(s)) # 0 }

\* oracle_max_scaled: x / max(a), as the fraction <<num, den>>
Oracle(a, m) == <<a[m], Ext(a, Len(a))>>
Same(p, q) == p[1] * q[2] = q[1] * p[2]

VARIABLES a, i, total, out
vars == <<a, i, total, out>>

\* high = max(a): one pass before the loop (skipped for an empty a).
Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ total = IF Running \/ a = << >> THEN 0 ELSE Ext(a, Len(a))
    /\ out = << >>

\* out.append(...); the decoy uses the maximum of the prefix seen so far.
Step ==
    /\ i <= Len(a)
    /\ IF Running
       THEN /\ total' = IF i = 1 \/ a[i] > total THEN a[i] ELSE total
            /\ out' = Append(out, <<a[i], IF i = 1 \/ a[i] > total THEN a[i] ELSE total>>)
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

\* The hoisted value never changes: the loop invariant that the rescan
\* version recomputed per element.
Hoisted == (~Running /\ a # << >>) => total = Ext(a, Len(a))

ResultCorrect == \A m \in 1..Len(out) : Same(out[m], Oracle(a, m))

FinalCorrect == i > Len(a) => Len(out) = Len(a) /\ ResultCorrect

Terminates == <>(i > Len(a))
=============================================================================
