-------------------------- MODULE DistinctInWindows -------------------------
(***************************************************************************)
(* distinct_in_windows_counts from library.toml as a state machine,        *)
(* checked against the `distinct_in_windows` specification on every list   *)
(* of length <= MaxLen over Vals and every k in 1..len(a) + 1. Positions   *)
(* are 1-based. The dict is a count per value; its size is the number of   *)
(* values whose count is positive (a key at 0 is deleted).                 *)
(*                                                                         *)
(*   for j, x in enumerate(a):                                             *)
(*       counts[x] += 1                                                    *)
(*       if j >= k: counts[a[j - k]] -= 1 (deleted at 0)                   *)
(*       if j >= k - 1: out.append(len(counts))                            *)
(*                                                                         *)
(* Decoy = TRUE is distinct_in_windows_stale_decoy: a key at 0 is kept, so *)
(* the size counts every value ever seen (DistinctInWindows_decoy.cfg).    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_distinct_in_windows: distinct values of each length-k window
Oracle(a, k) == [w \in 1..(Len(a) - k + 1) |-> Cardinality({ a[p] : p \in w..(w + k - 1) })]

VARIABLES a, k, j, counts, seen, out
vars == <<a, k, j, counts, seen, out>>

Init ==
    /\ a \in Inputs
    /\ k \in 1..(Len(a) + 1)
    /\ j = 1
    /\ counts = [v \in Vals |-> 0]
    /\ seen = {}
    /\ out = <<>>

Size(c, s) == IF Decoy THEN Cardinality(s) ELSE Cardinality({ v \in Vals : c[v] > 0 })

Step ==
    /\ j <= Len(a)
    /\ LET added == [counts EXCEPT ![a[j]] = @ + 1]
           c == IF j > k THEN [added EXCEPT ![a[j - k]] = @ - 1] ELSE added
           s == seen \cup {a[j]}
       IN /\ counts' = c
          /\ seen' = s
          /\ out' = IF j >= k THEN Append(out, Size(c, s)) ELSE out
    /\ j' = j + 1
    /\ UNCHANGED <<a, k>>

Done == j > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ k \in 1..(MaxLen + 1) /\ j \in 1..(MaxLen + 1)

\* counts hold the window ending before j: positions max(1, j - k) .. j - 1
CountsWindow == \A v \in Vals :
    counts[v] = Cardinality({ p \in (IF j - k > 1 THEN j - k ELSE 1)..(j - 1) : a[p] = v })

FinalCorrect == j > Len(a) => out = Oracle(a, k)

Terminates == <>(j > Len(a))
=============================================================================
