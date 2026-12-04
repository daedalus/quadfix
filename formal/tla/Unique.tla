------------------------------- MODULE Unique -------------------------------
(***************************************************************************)
(* unique_guarded from library.py as a state machine, checked against the  *)
(* `unique` specification (oracle_unique) on every input of length <=      *)
(* MaxLen over Vals \cup {U}. U models an unhashable element ([0]): equal  *)
(* to itself under ==, but `x in seen` on a set raises TypeError.          *)
(*                                                                         *)
(*   seen = set(); out = []                                                *)
(*   try:                                                                  *)
(*       for x in xs:                                                      *)
(*           if x not in seen: seen.add(x); out.append(x)                  *)
(*       return out                                                        *)
(*   except TypeError:                                                     *)
(*       out = []                                                          *)
(*       for x in xs:                                                      *)
(*           if x not in out: out.append(x)                                *)
(*       return out                                                        *)
(*                                                                         *)
(* FromKeys = TRUE is unique_fromkeys_decoy (list(dict.fromkeys(xs))): it  *)
(* raises on U (pc = "raise"). TLC should report a violation            *)
(* (Unique_decoy.cfg).                                                     *)
(* NaN identity is not modelled (TLA+ = is reflexive); the Python tests    *)
(* cover it.                                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, U, MaxLen, FromKeys

All == Vals \cup {U}
Inputs == UNION { [1..n -> All] : n \in 0..MaxLen }

\* oracle_unique: a[i] for every i with no earlier equal element, in order.
RECURSIVE Firsts(_, _)
Firsts(a, i) ==
    IF i > Len(a) THEN << >>
    ELSE (IF \A j \in 1..(i-1) : a[j] # a[i] THEN <<a[i]>> ELSE << >>) \o Firsts(a, i + 1)
Oracle(a) == Firsts(a, 1)

Range(s) == { s[j] : j \in 1..Len(s) }

VARIABLES a, i, seen, out, pc
vars == <<a, i, seen, out, pc>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ seen = {}
    /\ out = << >>
    /\ pc = "set"

\* Set path: hashing U raises TypeError (the decoy propagates it).
SetStep ==
    /\ pc = "set"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, seen, out>>
       ELSE IF a[i] = U
            THEN IF FromKeys
                 THEN pc' = "raise" /\ UNCHANGED <<i, seen, out>>
                 ELSE pc' = "list" /\ i' = 1 /\ out' = << >> /\ UNCHANGED seen
            ELSE /\ IF a[i] \in seen
                    THEN UNCHANGED <<seen, out>>
                    ELSE seen' = seen \cup {a[i]} /\ out' = Append(out, a[i])
                 /\ i' = i + 1
                 /\ UNCHANGED pc
    /\ UNCHANGED a

\* Fallback: list membership.
ListStep ==
    /\ pc = "list"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE /\ out' = IF a[i] \in Range(out) THEN out ELSE Append(out, a[i])
            /\ i' = i + 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, seen>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == SetStep \/ ListStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(SetStep \/ ListStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ seen \subseteq Vals
    /\ pc \in {"set", "list", "done", "raise"}

NoRaise == pc # "raise"

\* While scanning, out is the oracle of the prefix and seen is its range.
PrefixCorrect ==
    pc \in {"set", "list"} =>
        /\ out = Oracle(SubSeq(a, 1, i - 1))
        /\ (pc = "set" => seen = Range(out))

FinalCorrect == pc = "done" => out = Oracle(a)

\* Linear on the set path: one step per element (the fallback restarts once).
Bounded == i <= Len(a) + 1

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
