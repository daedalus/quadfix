---------------------------- MODULE SubarrayMinSum --------------------------
(***************************************************************************)
(* subarray_min_sum_stack from library.toml (int path) as a state machine, *)
(* checked against the `subarray_min_sum` specification on every list of   *)
(* length <= MaxLen over Vals. Positions are 1-based: left = 0 and         *)
(* right = n + 1 stand for "none" (Python: -1 and n).                      *)
(*                                                                         *)
(*   for i in range(n):                                                    *)
(*       while stack and a[stack[-1]] >= a[i]: right[stack.pop()] = i      *)
(*       left[i] = stack[-1] if stack else -1                              *)
(*       stack.append(i)                                                   *)
(*   return sum(a[i] * (i - left[i]) * (right[i] - i) for i in range(n))   *)
(*                                                                         *)
(* Decoy = TRUE is subarray_min_sum_strict_decoy: right is the next        *)
(* strictly smaller position, so equal minima are counted once per copy    *)
(* (SubarrayMinSum_decoy.cfg).                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Min(a, lo, hi) == CHOOSE v \in { a[p] : p \in lo..hi } : \A p \in lo..hi : v <= a[p]

RECURSIVE SumMins(_, _, _)
\* sum of Min(a, i, j) over i <= j <= n, for i from lo
SumMins(a, lo, j) == IF lo > Len(a) THEN 0
                     ELSE IF j > Len(a) THEN SumMins(a, lo + 1, lo + 1)
                     ELSE Min(a, lo, j) + SumMins(a, lo, j + 1)

\* oracle_subarray_min_sum: sum of the minimum of every non-empty run
Oracle(a) == SumMins(a, 1, 1)

RECURSIVE Weighted(_, _, _, _)
Weighted(a, l, r, k) == IF k > Len(a) THEN 0 ELSE a[k] * (k - l[k]) * (r[k] - k) + Weighted(a, l, r, k + 1)

\* the decoy's right: next strictly smaller position, else n + 1
StrictRight(a, k) == IF \E q \in (k + 1)..Len(a) : a[q] < a[k]
                     THEN CHOOSE q \in (k + 1)..Len(a) : a[q] < a[k] /\ \A m \in (k + 1)..(q - 1) : a[m] >= a[k]
                     ELSE Len(a) + 1

VARIABLES a, i, stack, left, right, res, fin
vars == <<a, i, stack, left, right, res, fin>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ stack = <<>>
    /\ left = [k \in 1..Len(a) |-> 0]
    /\ right = [k \in 1..Len(a) |-> Len(a) + 1]
    /\ res = 0
    /\ fin = FALSE

\* one pop (recording the popped position's right end), or record left and push
Step ==
    /\ i <= Len(a)
    /\ IF stack # <<>> /\ a[stack[Len(stack)]] >= a[i]
       THEN /\ right' = [right EXCEPT ![stack[Len(stack)]] = i]
            /\ stack' = SubSeq(stack, 1, Len(stack) - 1)
            /\ UNCHANGED <<i, left>>
       ELSE /\ left' = [left EXCEPT ![i] = IF stack # <<>> THEN stack[Len(stack)] ELSE 0]
            /\ stack' = Append(stack, i)
            /\ i' = i + 1
            /\ UNCHANGED right
    /\ UNCHANGED <<a, res, fin>>

Finish ==
    /\ i > Len(a) /\ ~fin
    /\ fin' = TRUE
    /\ res' = Weighted(a, left, IF Decoy THEN [k \in 1..Len(a) |-> StrictRight(a, k)] ELSE right, 1)
    /\ UNCHANGED <<a, i, stack, left, right>>

Done == fin /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1)

\* stack values strictly rise from bottom to top
StackRises == \A p \in 1..(Len(stack) - 1) : a[stack[p]] < a[stack[p + 1]]

\* every pushed position knows its previous strictly smaller position
LeftCorrect == \A k \in 1..(i - 1) :
    left[k] = IF \E q \in 1..(k - 1) : a[q] < a[k]
              THEN CHOOSE q \in 1..(k - 1) : a[q] < a[k] /\ \A m \in (q + 1)..(k - 1) : a[m] >= a[k]
              ELSE 0

FinalCorrect == fin => res = Oracle(a)

Terminates == <>fin
=============================================================================
