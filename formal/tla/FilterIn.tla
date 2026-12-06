------------------------------ MODULE FilterIn ------------------------------
(***************************************************************************)
(* filter_in_guarded from library.toml as a state machine, checked       *)
(* against the `filter_in` specification (oracle_filter_in) on every     *)
(* a of length <= MaxLenA and b of length <= MaxLenB over Vals \cup {U}. *)
(* U models an unhashable element ([0]): equal to itself under ==, but   *)
(* `set(b)` and `x in seen` raise TypeError on it.                       *)
(*                                                                       *)
(*   try:                                                                *)
(*       _members = set(ys)                                              *)
(*       return [x for x in xs if x in _members]                         *)
(*   except TypeError:                                                   *)
(*       return [x for x in xs if x in ys]                               *)
(*                                                                       *)
(* HashOnly = TRUE is filter_in_hash_decoy (no fallback): it raises on   *)
(* U (pc = "raise"). TLC should report a violation                       *)
(* (FilterIn_decoy.cfg).                                                 *)
(* NaN identity is not modelled (TLA+ = is reflexive); the Python tests  *)
(* cover it.                                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, U, MaxLenA, MaxLenB, HashOnly

All == Vals \cup {U}
Seqs(n) == UNION { [1..m -> All] : m \in 0..n }

Range(s) == { s[j] : j \in 1..Len(s) }

\* oracle_filter_in: a[i] for every i with an equal element in b, in order.
RECURSIVE Keep(_, _)
Keep(a, b) ==
    IF a = << >> THEN << >>
    ELSE (IF Head(a) \in Range(b) THEN <<Head(a)>> ELSE << >>) \o Keep(Tail(a), b)

VARIABLES a, b, i, seen, out, pc
vars == <<a, b, i, seen, out, pc>>

Init ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ i = 1
    /\ seen = {}
    /\ out = << >>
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

\* Set path: one membership test per element of a; U in a raises TypeError.
SetStep ==
    /\ pc = "set"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE IF a[i] = U
            THEN IF HashOnly
                 THEN pc' = "raise" /\ UNCHANGED <<i, out>>
                 ELSE pc' = "list" /\ i' = 1 /\ out' = << >>
            ELSE /\ out' = IF a[i] \in seen THEN Append(out, a[i]) ELSE out
                 /\ i' = i + 1
                 /\ UNCHANGED pc
    /\ UNCHANGED <<a, b, seen>>

\* Fallback: list membership.
ListStep ==
    /\ pc = "list"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE /\ out' = IF a[i] \in Range(b) THEN Append(out, a[i]) ELSE out
            /\ i' = i + 1
            /\ UNCHANGED pc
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
    /\ pc \in {"build", "set", "list", "done", "raise"}

NoRaise == pc # "raise"

\* While scanning, out is the oracle of the prefix; on the set path seen = range of b.
PrefixCorrect ==
    pc \in {"set", "list"} =>
        /\ out = Keep(SubSeq(a, 1, i - 1), b)
        /\ (pc = "set" => seen = Range(b))

FinalCorrect == pc = "done" => out = Keep(a, b)

\* Linear: one step per element of a on the set path (the fallback restarts once).
Bounded == i <= Len(a) + 1

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
