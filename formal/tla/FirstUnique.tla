----------------------------- MODULE FirstUnique ---------------------------
(***************************************************************************)
(* unique_first_counter from library.toml (hashable path) as a state       *)
(* machine, checked against the `first_unique` specification on every list *)
(* of length <= MaxLen over Vals. Positions are 1-based; the answer is the *)
(* position, or 0 for none (Python: index, or -1).                         *)
(*                                                                         *)
(*   counts = Counter(a)                                                   *)
(*   for i in range(n): if counts[a[i]] == 1: return i                     *)
(*   return -1                                                             *)
(*                                                                         *)
(* Decoy = TRUE is unique_first_later_decoy: unique among the later items  *)
(* only (FirstUnique_decoy.cfg). The unguarded-hash decoy is Python-only.  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Count(a, x) == Cardinality({ p \in 1..Len(a) : a[p] = x })

\* oracle_first_unique: first position whose item occurs exactly once; 0 if none
Oracle(a) == IF \E p \in 1..Len(a) : Count(a, a[p]) = 1
             THEN CHOOSE p \in 1..Len(a) : Count(a, a[p]) = 1 /\ \A q \in 1..(p - 1) : Count(a, a[q]) # 1
             ELSE 0

VARIABLES a, i, cnt, scanning, res
vars == <<a, i, cnt, scanning, res>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ cnt = [x \in Vals |-> 0]
    /\ scanning = FALSE
    /\ res = -1

Count1 ==
    /\ ~scanning /\ i <= Len(a)
    /\ cnt' = [cnt EXCEPT ![a[i]] = @ + 1]
    /\ i' = i + 1
    /\ UNCHANGED <<a, scanning, res>>

StartScan == ~scanning /\ i > Len(a) /\ scanning' = TRUE /\ i' = 1 /\ UNCHANGED <<a, cnt, res>>

Unique(p) == IF Decoy THEN \A q \in (p + 1)..Len(a) : a[q] # a[p] ELSE cnt[a[p]] = 1

Scan ==
    /\ scanning /\ res = -1 /\ i <= Len(a)
    /\ IF Unique(i) THEN res' = i /\ UNCHANGED i ELSE i' = i + 1 /\ UNCHANGED res
    /\ UNCHANGED <<a, cnt, scanning>>

Finish == scanning /\ res = -1 /\ i > Len(a) /\ res' = 0 /\ UNCHANGED <<a, i, cnt, scanning>>

Done == res >= 0 /\ UNCHANGED vars

Next == Count1 \/ StartScan \/ Scan \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Count1 \/ StartScan \/ Scan \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ res \in -1..MaxLen

\* the counter holds exactly the occurrences read so far
CountsMatch == ~scanning => \A x \in Vals : cnt[x] = Cardinality({ p \in 1..(i - 1) : a[p] = x })

FinalCorrect == res >= 0 => res = Oracle(a)

Terminates == <>(res >= 0)
=============================================================================
