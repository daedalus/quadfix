--------------------------- MODULE UniqueIntersection ---------------------------
(***************************************************************************)
(* unique_intersection_guarded from library.toml as a state machine,      *)
(* checked against the `unique_intersection` specification                *)
(* (oracle_unique_intersection) on every a of length <= MaxLenA and b of  *)
(* length <= MaxLenB over Vals \cup {U}. U models an unhashable element   *)
(* ([0]): equal to itself under ==, but `set(b)` and `x in _members`      *)
(* raise TypeError on it.                                                  *)
(*                                                                         *)
(*   try:                                                                  *)
(*       _members = set(ys)                                                *)
(*       _seen = set()                                                     *)
(*       out = []                                                          *)
(*       for x in xs:                                                      *)
(*           if x in _members and x not in _seen:                          *)
(*               _seen.add(x)                                              *)
(*               out.append(x)                                             *)
(*       return out                                                        *)
(*   except TypeError:                                                     *)
(*       out = []                                                          *)
(*       for x in xs:                                                      *)
(*           if x in ys and x not in out:                                  *)
(*               out.append(x)                                             *)
(*       return out                                                        *)
(*                                                                         *)
(* HashOnly = TRUE is unique_intersection_hash_decoy (no fallback): it    *)
(* raises on U (pc = "raise"). TLC should report a violation              *)
(* (UniqueIntersection_decoy.cfg).                                         *)
(* NaN identity is not modelled (TLA+ = is reflexive); the Python tests   *)
(* cover it.                                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, U, MaxLenA, MaxLenB, HashOnly

All == Vals \cup {U}
Seqs(n) == UNION { [1..m -> All] : m \in 0..n }

Range(s) == { s[j] : j \in 1..Len(s) }

\* oracle_unique_intersection: a[i] for every i with no equal a[j], j < i,
\* and an equal element in b, in order.
RECURSIVE Oracle(_, _)
Oracle(a, b) ==
    IF a = << >> THEN << >>
    ELSE LET n == Len(a)
             p == Oracle(SubSeq(a, 1, n - 1), b)
         IN IF a[n] \in Range(b) /\ a[n] \notin Range(SubSeq(a, 1, n - 1))
            THEN Append(p, a[n])
            ELSE p

VARIABLES a, b, i, members, seen, out, pc
vars == <<a, b, i, members, seen, out, pc>>

Init ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ i = 1
    /\ members = {}
    /\ seen = {}
    /\ out = << >>
    /\ pc = "build"

\* set(ys): hashing U raises TypeError (the decoy propagates it).
BuildStep ==
    /\ pc = "build"
    /\ IF U \in Range(b)
       THEN IF HashOnly
            THEN pc' = "raise" /\ UNCHANGED members
            ELSE pc' = "list" /\ UNCHANGED members
       ELSE pc' = "set" /\ members' = Range(b)
    /\ UNCHANGED <<a, b, i, seen, out>>

\* Set path: one membership test per element of a; U in a raises TypeError and
\* restarts on the list path with an empty output.
SetStep ==
    /\ pc = "set"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, seen, out>>
       ELSE IF a[i] = U
            THEN IF HashOnly
                 THEN pc' = "raise" /\ UNCHANGED <<i, seen, out>>
                 ELSE pc' = "list" /\ i' = 1 /\ seen' = {} /\ out' = << >>
            ELSE /\ IF a[i] \in members /\ a[i] \notin seen
                    THEN seen' = seen \cup {a[i]} /\ out' = Append(out, a[i])
                    ELSE UNCHANGED <<seen, out>>
                 /\ i' = i + 1
                 /\ UNCHANGED pc
    /\ UNCHANGED <<a, b, members>>

\* Fallback: list membership against b and against the output.
ListStep ==
    /\ pc = "list"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE /\ out' = IF a[i] \in Range(b) /\ a[i] \notin Range(out)
                      THEN Append(out, a[i]) ELSE out
            /\ i' = i + 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, b, members, seen>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == BuildStep \/ SetStep \/ ListStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(BuildStep \/ SetStep \/ ListStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ i \in 1..(MaxLenA + 1)
    /\ members \subseteq Vals
    /\ seen \subseteq Vals
    /\ pc \in {"build", "set", "list", "done", "raise"}

NoRaise == pc # "raise"

\* While scanning, out is the oracle of the prefix; on the set path members =
\* range of b and seen = range of out.
PrefixCorrect ==
    pc \in {"set", "list"} =>
        /\ out = Oracle(SubSeq(a, 1, i - 1), b)
        /\ (pc = "set" => members = Range(b) /\ seen = Range(out))

FinalCorrect == pc = "done" => out = Oracle(a, b)

\* Linear: one step per element of a on the set path (the fallback restarts once).
Bounded == i <= Len(a) + 1

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
