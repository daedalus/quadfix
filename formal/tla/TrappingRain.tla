----------------------------- MODULE TrappingRain -----------------------------
(***************************************************************************)
(* rain_two_pointer from library.toml (int path) as a state machine,       *)
(* checked against the `trapping_rain_water` specification on every input  *)
(* of length <= MaxLen over Vals.                                          *)
(*                                                                         *)
(*   left, right = 0, n - 1;  left_max = right_max = total = 0             *)
(*   while left < right:                                                   *)
(*       if h[left] < h[right]:  charge h[left] against left_max; left++   *)
(*       else:                   charge h[right] against right_max; right--*)
(*   return total                                                          *)
(*                                                                         *)
(* Decoy = FALSE is rain_two_pointer. Decoy = TRUE is rain_wrong_side_decoy*)
(* (the taller side moves first, TrappingRain_decoy.cfg). The one-step-    *)
(* early loop bound of rain_boundary_decoy is checked in Python.           *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Max(S) == CHOOSE v \in S : \A w \in S : w <= v
Min2(x, y) == IF x < y THEN x ELSE y

\* oracle_trapping_rain_water: water above bar i is min(left max, right max) - h[i]
W(a, i) == Min2(Max({ a[j] : j \in 1..i }), Max({ a[j] : j \in i..Len(a) })) - a[i]

RECURSIVE SumW(_, _, _)
SumW(a, lo, hi) == IF lo > hi THEN 0 ELSE W(a, lo) + SumW(a, lo + 1, hi)

Oracle(a) == SumW(a, 1, Len(a))

VARIABLES a, l, r, lmax, rmax, total
vars == <<a, l, r, lmax, rmax, total>>

Init ==
    /\ a \in Inputs
    /\ l = 1
    /\ r = Len(a)
    /\ lmax = 0
    /\ rmax = 0
    /\ total = 0

GoLeft == IF Decoy THEN a[l] > a[r] ELSE a[l] < a[r]

Step ==
    /\ l < r
    /\ IF GoLeft
       THEN /\ IF a[l] >= lmax
                THEN lmax' = a[l] /\ total' = total
                ELSE lmax' = lmax /\ total' = total + lmax - a[l]
            /\ l' = l + 1
            /\ UNCHANGED <<r, rmax>>
       ELSE /\ IF a[r] >= rmax
                THEN rmax' = a[r] /\ total' = total
                ELSE rmax' = rmax /\ total' = total + rmax - a[r]
            /\ r' = r - 1
            /\ UNCHANGED <<l, lmax>>
    /\ UNCHANGED a

Done == l >= r /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ l \in 1..(MaxLen + 1)
    /\ r \in 0..MaxLen

\* the maxes are those of the bars already passed on each side
MaxesAreSeen ==
    /\ lmax = IF l = 1 THEN 0 ELSE Max({ a[j] : j \in 1..(l - 1) })
    /\ rmax = IF r = Len(a) THEN 0 ELSE Max({ a[j] : j \in (r + 1)..Len(a) })

\* water of every bar already passed is final: it equals the true water above that bar
PassedBarsAreFinal == total = SumW(a, 1, l - 1) + SumW(a, r + 1, Len(a))

FinalCorrect == l >= r => total = Oracle(a)

Terminates == <>(l >= r)
=============================================================================
