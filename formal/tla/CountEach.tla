----------------------------- MODULE CountEach ------------------------------
(***************************************************************************)
(* count_each_guarded from library.toml as a state machine, checked        *)
(* against the `count_each` specification (oracle_count_each) on every a   *)
(* of length <= MaxLen over Vals \cup {U}. U models an unhashable element  *)
(* ([0]): equal to itself under ==, but a dict key lookup raises           *)
(* TypeError on it.                                                        *)
(*                                                                         *)
(*   try:                                                                  *)
(*       _counts = {}                                                      *)
(*       for x in a:                                                       *)
(*           _counts[x] = _counts.get(x, 0) + 1                            *)
(*       return [_counts[x] for x in a]                                    *)
(*   except TypeError:                                                     *)
(*       return [a.count(x) for x in a]                                    *)
(*                                                                         *)
(* HashOnly = TRUE is count_each_hash_decoy (no fallback): it raises on U  *)
(* (pc = "raise"). TLC should report a violation (CountEach_decoy.cfg).    *)
(* NaN identity is not modelled (TLA+ = is reflexive); the Python tests    *)
(* cover it.                                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, U, MaxLen, HashOnly

All == Vals \cup {U}
Inputs == UNION { [1..m -> All] : m \in 0..MaxLen }

\* oracle_count_each: the m-th output is the number of items equal to a[m].
Count(s, x) == Cardinality({ j \in 1..Len(s) : s[j] = x })
Expected(s) == [m \in 1..Len(s) |-> Count(s, s[m])]

VARIABLES a, i, counts, out, pc
vars == <<a, i, counts, out, pc>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ counts = [v \in All |-> 0]
    /\ out = << >>
    /\ pc = "build"

\* _counts[x] += 1: hashing U raises TypeError (the decoy propagates it).
BuildStep ==
    /\ pc = "build"
    /\ IF i > Len(a)
       THEN pc' = "emit" /\ i' = 1 /\ UNCHANGED counts
       ELSE IF a[i] = U
            THEN IF HashOnly
                 THEN pc' = "raise" /\ UNCHANGED <<i, counts>>
                 ELSE pc' = "list" /\ i' = 1 /\ UNCHANGED counts
            ELSE /\ counts' = [counts EXCEPT ![a[i]] = @ + 1]
                 /\ i' = i + 1
                 /\ UNCHANGED pc
    /\ UNCHANGED <<a, out>>

\* [_counts[x] for x in a]: one lookup per item.
EmitStep ==
    /\ pc = "emit"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE /\ out' = Append(out, counts[a[i]])
            /\ i' = i + 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, counts>>

\* Fallback: a.count(x) per item.
ListStep ==
    /\ pc = "list"
    /\ IF i > Len(a)
       THEN pc' = "done" /\ UNCHANGED <<i, out>>
       ELSE /\ out' = Append(out, Count(a, a[i]))
            /\ i' = i + 1
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, counts>>

Done == pc \in {"done", "raise"} /\ UNCHANGED vars

Next == BuildStep \/ EmitStep \/ ListStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(BuildStep \/ EmitStep \/ ListStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ counts \in [All -> Nat]
    /\ pc \in {"build", "emit", "list", "done", "raise"}

NoRaise == pc # "raise"

\* Pass 1: counts = occurrences in the prefix seen; pass 2 reads them; the
\* fallback and pass 2 keep out = the oracle of the prefix.
PrefixCorrect ==
    /\ (pc = "build" => \A v \in Vals : counts[v] = Count(SubSeq(a, 1, i - 1), v))
    /\ (pc = "emit" => \A v \in Vals : counts[v] = Count(a, v))
    /\ (pc \in {"emit", "list"} => out = SubSeq(Expected(a), 1, i - 1))

FinalCorrect == pc = "done" => out = Expected(a)

\* Linear: one step per item in each pass (the fallback restarts once).
Bounded == i <= Len(a) + 1

Terminates == <>(pc \in {"done", "raise"})
=============================================================================
