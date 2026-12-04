------------------------------ MODULE WindowSum ------------------------------
(***************************************************************************)
(* wsum_running (int path) from library.py as a state machine, checked     *)
(* against the `window_sum` specification (oracle_window_sum) on every     *)
(* integer list of length <= MaxLen over Vals and every k in 1..n+1.       *)
(*                                                                         *)
(*   if k > n: return []                                                   *)
(*   total = sum(a[:k]); result = [total]                                  *)
(*   for i in range(k, n):                                                 *)
(*       total += a[i] - a[i - k]      # a[i - k + 1] in the decoy         *)
(*       result.append(total)                                              *)
(*                                                                         *)
(* The non-int path (sum() per window) is the specification itself; floats *)
(* and wsum_unguarded_decoy are covered by the Python tests only.          *)
(* OffByOne = TRUE is wsum_offbyone_decoy. TLC should report a violation   *)
(* (WindowSum_decoy.cfg). 1-based: Python a[i] is a[i + 1] here.           *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, OffByOne

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_)
Sum(s) == IF s = << >> THEN 0 ELSE Head(s) + Sum(Tail(s))

\* oracle_window_sum: sum of a[p..p+k-1] for every start p.
Window(a, k, p) == Sum(SubSeq(a, p, p + k - 1))
Oracle(a, k) == [p \in 1..(Len(a) - k + 1) |-> Window(a, k, p)]

VARIABLES a, k, i, total, result, pc
vars == <<a, k, i, total, result, pc>>

Out == IF OffByOne THEN i - k + 1 ELSE i - k

Init ==
    /\ a \in Inputs
    /\ k \in 1..(Len(a) + 1)
    /\ i = k + 1
    /\ total = IF k > Len(a) THEN 0 ELSE Sum(SubSeq(a, 1, k))
    /\ result = IF k > Len(a) THEN << >> ELSE <<Sum(SubSeq(a, 1, k))>>
    /\ pc = IF k >= Len(a) THEN "done" ELSE "slide"

\* total += a[i] - a[out]; result.append(total)
Slide ==
    /\ pc = "slide"
    /\ total' = total + a[i] - a[Out]
    /\ result' = Append(result, total + a[i] - a[Out])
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

\* Every emitted window sum equals the oracle's.
ResultCorrect == \A p \in 1..Len(result) : p + k - 1 <= Len(a) /\ result[p] = Window(a, k, p)

\* The running total is the sum of the current window.
TotalIsWindow == Len(result) > 0 => total = Window(a, k, Len(result))

FinalCorrect == pc = "done" => result = Oracle(a, k)

\* One step per element after the first window.
Bounded == Len(result) <= Len(a)

Terminates == <>(pc = "done")
=============================================================================
