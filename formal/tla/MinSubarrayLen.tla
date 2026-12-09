--------------------------- MODULE MinSubarrayLen --------------------------
(***************************************************************************)
(* minlen_window from library.toml (window path: t >= 1, items >= 0) as a  *)
(* state machine, checked against the `min_subarray_len` specification on  *)
(* every list of length <= MaxLen over Vals and every t in Targets.        *)
(*                                                                         *)
(*   for right in range(n):                                                *)
(*       total += a[right]                                                 *)
(*       while total >= t:                                                 *)
(*           best = min(best, right - left + 1)  (0 = none yet)            *)
(*           total -= a[left]; left += 1                                   *)
(*                                                                         *)
(* Decoy = TRUE is minlen_shrink_once_decoy: `if` where the loop has       *)
(* `while` (MinSubarrayLen_decoy.cfg). The exact-sum decoy is checked in   *)
(* Python.                                                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..3
Targets == 1..6

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _, _)
Sum(a, i, j) == IF i > j THEN 0 ELSE a[i] + Sum(a, i + 1, j)

\* oracle_min_subarray_len: shortest non-empty run with sum >= t, 0 if none
Hits(a, t) == { r \in (1..Len(a)) \X (1..Len(a)) : r[1] <= r[2] /\ Sum(a, r[1], r[2]) >= t }
Lens(a, t) == { r[2] - r[1] + 1 : r \in Hits(a, t) }
Oracle(a, t) ==
    IF Hits(a, t) = {} THEN 0 ELSE CHOOSE m \in Lens(a, t) : \A x \in Lens(a, t) : m <= x

VARIABLES a, t, left, right, total, best, phase
vars == <<a, t, left, right, total, best, phase>>

Init ==
    /\ a \in Inputs
    /\ t \in Targets
    /\ left = 1
    /\ right = 0
    /\ total = 0
    /\ best = 0
    /\ phase = "extend"

Extend ==
    /\ phase = "extend"
    /\ right < Len(a)
    /\ right' = right + 1
    /\ total' = total + a[right + 1]
    /\ phase' = "shrink"
    /\ UNCHANGED <<a, t, left, best>>

Shrink ==
    /\ phase = "shrink"
    /\ IF total >= t
       THEN /\ best' = IF best = 0 \/ right - left + 1 < best THEN right - left + 1 ELSE best
            /\ total' = total - a[left]
            /\ left' = left + 1
            /\ phase' = IF Decoy THEN "extend" ELSE "shrink"
       ELSE /\ phase' = "extend" /\ UNCHANGED <<best, total, left>>
    /\ UNCHANGED <<a, t, right>>

Finish == phase = "extend" /\ right = Len(a) /\ phase' = "done" /\ UNCHANGED <<a, t, left, right, total, best>>

Done == phase = "done" /\ UNCHANGED vars

Next == Extend \/ Shrink \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Extend \/ Shrink \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ t \in Targets /\ best \in 0..MaxLen /\ left \in 1..(MaxLen + 1)

\* total is the sum of the window left..right
WindowSum == total = Sum(a, left, right)

\* after shrinking, the window is below t, so no shorter window ending here was missed
FinalCorrect == phase = "done" => best = Oracle(a, t)

Terminates == <>(phase = "done")
=============================================================================
