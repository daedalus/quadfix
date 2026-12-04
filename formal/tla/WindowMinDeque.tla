--------------------------- MODULE WindowMinDeque ---------------------------
(***************************************************************************)
(* swmin_deque from library.toml as a state machine, checked against the  *)
(* `sliding_window_min` specification for every input of length         *)
(* <= MaxLen over Vals and every window size k in 1..Len(a)+1.             *)
(*                                                                         *)
(*   def swmin_deque(a, k):                                                *)
(*       q = deque(); result = []                                          *)
(*       for i, x in enumerate(a):                                         *)
(*           while q and q[0] <= i - k:     # missing in the decoy         *)
(*               q.popleft()                                               *)
(*           while q and a[q[-1]] >= x:                                    *)
(*               q.pop()                                                   *)
(*           q.append(i)                                                   *)
(*           if i >= k - 1:                                                *)
(*               result.append(a[q[0]])                                    *)
(*       return result                                                     *)
(*                                                                         *)
(* Indices are 1-based: the window ending at i is i-k+1..i, and it is      *)
(* complete when i >= k.                                                   *)
(*                                                                         *)
(* Expire = TRUE  is swmin_deque.                                          *)
(* Expire = FALSE is swmin_noexpiry_decoy (WindowMinDeque_decoy.cfg).      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Expire

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* Minimum of a[lo..hi] (lo <= hi).
RangeMin(a, lo, hi) ==
    CHOOSE v \in {a[j] : j \in lo..hi} : \A j \in lo..hi : v <= a[j]

\* oracle_sliding_window_min: the m-th output is the minimum of a[m..m+k-1].
Oracle(a, k, m) == RangeMin(a, m, m + k - 1)
OutLen(a, k) == IF Len(a) >= k THEN Len(a) - k + 1 ELSE 0

VARIABLES a, k, i, q, result, pops, pc
vars == <<a, k, i, q, result, pops, pc>>

Last == q[Len(q)]

Init ==
    /\ a \in Inputs
    /\ k \in 1..(Len(a) + 1)
    /\ i = 1
    /\ q = << >>
    /\ result = << >>
    /\ pops = 0
    /\ pc = IF Len(a) = 0 THEN "done" ELSE "expire"

\* while q and q[0] <= i - k: q.popleft()
ExpireFront ==
    /\ pc = "expire"
    /\ IF Expire /\ q # << >> /\ Head(q) <= i - k
       THEN /\ q' = Tail(q)
            /\ pops' = pops + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "back"
            /\ UNCHANGED <<q, pops>>
    /\ UNCHANGED <<a, k, i, result>>

\* while q and a[q[-1]] >= x: q.pop()
PopBack ==
    /\ pc = "back"
    /\ IF q # << >> /\ a[Last] >= a[i]
       THEN /\ q' = SubSeq(q, 1, Len(q) - 1)
            /\ pops' = pops + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "push"
            /\ UNCHANGED <<q, pops>>
    /\ UNCHANGED <<a, k, i, result>>

\* q.append(i); emit the front once the first window is complete.
Push ==
    /\ pc = "push"
    /\ q' = Append(q, i)
    /\ result' = IF i >= k THEN Append(result, a[Head(Append(q, i))]) ELSE result
    /\ i' = i + 1
    /\ pc' = IF i = Len(a) THEN "done" ELSE "expire"
    /\ UNCHANGED <<a, k, pops>>

Done == pc = "done" /\ UNCHANGED vars

Next == ExpireFront \/ PopBack \/ Push \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(ExpireFront \/ PopBack \/ Push)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in 1..(MaxLen + 1)
    /\ i \in 1..(MaxLen + 1)
    /\ q \in Seq(1..MaxLen)
    /\ result \in Seq(Vals)
    /\ pops \in 0..MaxLen
    /\ pc \in {"expire", "back", "push", "done"}

ResultCorrect == \A m \in 1..Len(result) : result[m] = Oracle(a, k, m)

FinalCorrect == pc = "done" => Len(result) = OutLen(a, k) /\ ResultCorrect

\* The deque holds earlier indices in increasing order whose values strictly
\* increase from front to back.
DequeMonotone ==
    /\ \A p \in 1..Len(q) : q[p] < i
    /\ \A p \in 1..(Len(q) - 1) : q[p] < q[p+1] /\ a[q[p]] < a[q[p+1]]

\* Before the push, the front (or i itself if the deque is empty) holds the
\* minimum of the complete window ending at i.
FrontIsMin ==
    (pc = "push" /\ i >= k) =>
        a[IF q = << >> THEN i ELSE Head(q)] = RangeMin(a, i - k + 1, i)

\* Every index is pushed once and popped (from either end) at most once:
\* the two inner loops together run at most Len(a) times.
Amortized ==
    /\ pops + Len(q) = i - 1
    /\ pops <= Len(a)

Terminates == <>(pc = "done")
=============================================================================
