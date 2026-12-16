------------------------- MODULE WeightedWindowSum -------------------------
(***************************************************************************)
(* wwsum_running (int path) checked against oracle_weighted_window_sum on  *)
(* every list over Vals of length <= MaxLen and every k in 1..n+1.         *)
(* Stale = TRUE is wwsum_stale_decoy: the window sum is slid before it is  *)
(* subtracted. 1-based: Python a[i] is a[i + 1] here.                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Stale

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_)
Sum(s) == IF s = << >> THEN 0 ELSE Head(s) + Sum(Tail(s))

Window(a, k, p) == Sum(SubSeq(a, p, p + k - 1))
Weighted(a, k, p) == Sum([j \in 1..k |-> j * a[p + j - 1]])
Oracle(a, k) == [p \in 1..(Len(a) - k + 1) |-> Weighted(a, k, p)]

VARIABLES a, k, i, window, total, result, pc
vars == <<a, k, i, window, total, result, pc>>

Init ==
    /\ a \in Inputs
    /\ k \in 1..(Len(a) + 1)
    /\ i = k + 1
    /\ window = IF k > Len(a) THEN 0 ELSE Window(a, k, 1)
    /\ total = IF k > Len(a) THEN 0 ELSE Weighted(a, k, 1)
    /\ result = IF k > Len(a) THEN << >> ELSE <<Weighted(a, k, 1)>>
    /\ pc = IF k >= Len(a) THEN "done" ELSE "slide"

Slide ==
    /\ pc = "slide"
    /\ window' = window + a[i] - a[i - k]
    /\ total' = total + k * a[i] - (IF Stale THEN window' ELSE window)
    /\ result' = Append(result, total')
    /\ i' = i + 1
    /\ pc' = IF i = Len(a) THEN "done" ELSE "slide"
    /\ UNCHANGED <<a, k>>

Done == pc = "done" /\ UNCHANGED vars

Next == Slide \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Slide)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in 1..(MaxLen + 1)
    /\ pc \in {"slide", "done"}

ResultCorrect == \A p \in 1..Len(result) : p + k - 1 <= Len(a) /\ result[p] = Weighted(a, k, p)
StateIsWindow == Len(result) > 0 =>
    /\ window = Window(a, k, Len(result))
    /\ total = Weighted(a, k, Len(result))
FinalCorrect == pc = "done" => result = Oracle(a, k)
Bounded == Len(result) <= Len(a)
Terminates == <>(pc = "done")
=============================================================================
