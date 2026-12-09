----------------------- MODULE FirstMissingPositive -----------------------
(***************************************************************************)
(* missing_set from library.toml (exact int path) as a state machine,      *)
(* checked against the `first_missing_positive` specification on every     *)
(* list of length <= MaxLen over Vals.                                     *)
(*                                                                         *)
(*   present = set(a); k = 1                                               *)
(*   while k in present: k += 1                                            *)
(*   return k                                                              *)
(*                                                                         *)
(* Decoy = TRUE is missing_zero_decoy: k starts at 0                       *)
(* (FirstMissingPositive_decoy.cfg). The count decoy is a Python check.    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == -1..3

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_first_missing_positive: the smallest k >= 1 that is not an item
Oracle(a) == CHOOSE k \in 1..(Len(a) + 1) :
    /\ \A p \in 1..Len(a) : a[p] # k
    /\ \A m \in 1..(k - 1) : \E p \in 1..Len(a) : a[p] = m

VARIABLES a, i, present, k, fin
vars == <<a, i, present, k, fin>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ present = {}
    /\ k = IF Decoy THEN 0 ELSE 1
    /\ fin = FALSE

Build ==
    /\ ~fin
    /\ i <= Len(a)
    /\ present' = present \cup {a[i]}
    /\ i' = i + 1
    /\ UNCHANGED <<a, k, fin>>

Probe ==
    /\ ~fin
    /\ i > Len(a)
    /\ IF k \in present THEN k' = k + 1 /\ UNCHANGED fin ELSE fin' = TRUE /\ UNCHANGED k
    /\ UNCHANGED <<a, i, present>>

Done == fin /\ UNCHANGED vars

Next == Build \/ Probe \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Build \/ Probe)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ present \subseteq Vals /\ fin \in BOOLEAN

\* present holds exactly the items read so far
PresentIsPrefix == present = { a[p] : p \in 1..(i - 1) }

\* while probing, every value below k is present (k starts at 1)
BelowIsPresent == (~Decoy /\ i > Len(a)) => \A m \in 1..(k - 1) : m \in present

FinalCorrect == fin => k = Oracle(a)

Terminates == <>fin
=============================================================================
