---------------------------- MODULE SubsetCheck -----------------------------
(***************************************************************************)
(* subset_guarded from library.toml as a state machine, checked against  *)
(* the `subset_check` specification (oracle_subset_check) on every a of  *)
(* length <= MaxLenA and b of length <= MaxLenB over Vals \cup {U}. U    *)
(* models an unhashable element ([0]): equal to itself under ==, but     *)
(* `set(b)` and `x in _members` raise TypeError on it.                   *)
(*                                                                       *)
(*   try:                                                                *)
(*       _members = set(ys)                                              *)
(*       return all(x in _members for x in xs)                           *)
(*   except TypeError:                                                   *)
(*       return all(x in ys for x in xs)                                 *)
(*                                                                       *)
(* all() stops at the first item that is missing, so an unhashable item  *)
(* after it is never reached. HashOnly = TRUE is subset_hash_decoy (no   *)
(* fallback): it raises on U (pc = "raise"). TLC should report a violation*)
(* (SubsetCheck_decoy.cfg).                                              *)
(* NaN identity is not modelled (TLA+ = is reflexive); the Python tests  *)
(* cover it.                                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, U, MaxLenA, MaxLenB, HashOnly

All == Vals \cup {U}
Seqs(n) == UNION { [1..m -> All] : m \in 0..n }

Range(s) == { s[j] : j \in 1..Len(s) }

\* oracle_subset_check: every a[i] has an equal element in b.
Subset(a, b) == \A j \in 1..Len(a) : a[j] \in Range(b)

VARIABLES a, b, i, seen, out, pc
vars == <<a, b, i, seen, out, pc>>

Init ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ i = 1
    /\ seen = {}
    /\ out = TRUE
    /\ pc = "build"

\* set(b): hashing U raises TypeError (the decoy propagates it).
BuildStep ==
    /\ pc = "build"
    /\ IF U \in Range(b)
       THEN IF HashOnly
            THEN pc' = "raise" /\ UNCHANGED <<seen, out, i>>
            ELSE pc' = "list" /\ UNCHANGED <<seen, out, i>>
       ELSE pc' = "set" /\ seen' = Range(b) /\ UNCHANGED <<out, i>>
    /\ UNCHANGED <<a, b>>

\* Set path: one membership test per item of a; a missing item ends the scan
\* with False; U in a raises TypeError.
SetStep ==
    /\ pc = "set"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE IF a[i] = U
            THEN IF HashOnly
                 THEN pc' = "raise" /\ UNCHANGED <<i, out>>
                 ELSE pc' = "list" /\ i' = 1 /\ out' = TRUE
            ELSE IF a[i] \in seen
                 THEN i' = i + 1 /\ UNCHANGED <<pc, out>>
                 ELSE pc' = "done" /\ out' = FALSE /\ UNCHANGED i
    /\ UNCHANGED <<a, b, seen>>

\* Fallback: list membership.
ListStep ==
    /\ pc = "list"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE IF a[i] \in Range(b)
            THEN i' = i + 1 /\ UNCHANGED <<pc, out>>
            ELSE pc' = "done" /\ out' = FALSE /\ UNCHANGED i
    /\ UNCHANGED <<a, b, seen>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == BuildStep \/ SetStep \/ ListStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(BuildStep \/ SetStep \/ ListStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ i \in 1..(MaxLenA + 1)
    /\ seen \subseteq Vals
    /\ out \in BOOLEAN
    /\ pc \in {"build", "set", "list", "done", "raise"}

NoRaise == pc # "raise"

\* While scanning, every item before i is in b; on the set path seen = range of b.
PrefixCorrect ==
    pc \in {"set", "list"} =>
        /\ out
        /\ \A j \in 1..(i - 1) : a[j] \in Range(b)
        /\ (pc = "set" => seen = Range(b))

FinalCorrect == pc = "done" => out = Subset(a, b)

\* Linear: one step per item of a on the set path (the fallback restarts once).
Bounded == i <= Len(a) + 1

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
