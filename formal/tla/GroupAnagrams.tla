---------------------------- MODULE GroupAnagrams ---------------------------
(***************************************************************************)
(* group_anagrams_dict from library.toml (str path) as a state machine,    *)
(* checked against the `group_anagrams` specification on every list of     *)
(* <= MaxWords words, each of length <= MaxWord over Vals. A group holds   *)
(* word positions (1-based); its key is the first word's letter counts     *)
(* (the sorted word). The dict keeps insertion order, so groups are a      *)
(* sequence and a new key is appended.                                     *)
(*                                                                         *)
(*   for w in words: groups.setdefault("".join(sorted(w)), []).append(w)   *)
(*                                                                         *)
(* Decoy = TRUE is group_anagrams_set_decoy: the key is the set of letters *)
(* (GroupAnagrams_decoy.cfg).                                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxWords, MaxWord, Decoy

Vals == 1..2

Words == UNION { [1..n -> Vals] : n \in 0..MaxWord }
Inputs == UNION { [1..n -> Words] : n \in 0..MaxWords }

Counts(w) == [c \in Vals |-> Cardinality({ q \in 1..Len(w) : w[q] = c })]
Key(w) == IF Decoy THEN { w[q] : q \in 1..Len(w) } ELSE Counts(w)

Range(g) == { g[q] : q \in 1..Len(g) }
Ascending(g) == \A q \in 1..(Len(g) - 1) : g[q] < g[q + 1]

\* oracle_group_anagrams: groups are exactly the classes of equal letter counts, positions
\* ascending inside a group, groups ordered by their first position
Correct(ws, gs) ==
    /\ UNION { Range(gs[k]) : k \in 1..Len(gs) } = 1..Len(ws)
    /\ \A k \in 1..Len(gs) :
        /\ Len(gs[k]) > 0
        /\ Ascending(gs[k])
        /\ Range(gs[k]) = { q \in 1..Len(ws) : Counts(ws[q]) = Counts(ws[gs[k][1]]) }
    /\ \A k \in 1..(Len(gs) - 1) : gs[k][1] < gs[k + 1][1]

VARIABLES ws, i, gs
vars == <<ws, i, gs>>

Init == ws \in Inputs /\ i = 1 /\ gs = <<>>

\* the group whose key matches word i, or a new group at the end
Step ==
    /\ i <= Len(ws)
    /\ IF \E k \in 1..Len(gs) : Key(ws[gs[k][1]]) = Key(ws[i])
       THEN LET k == CHOOSE k \in 1..Len(gs) : Key(ws[gs[k][1]]) = Key(ws[i])
            IN gs' = [gs EXCEPT ![k] = Append(@, i)]
       ELSE gs' = Append(gs, <<i>>)
    /\ i' = i + 1
    /\ UNCHANGED ws

Done == i > Len(ws) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == ws \in Inputs /\ i \in 1..(MaxWords + 1)

\* the groups so far are the oracle's grouping of the words read so far
PrefixGrouped == ~Decoy => Correct(SubSeq(ws, 1, i - 1), gs)

FinalCorrect == i > Len(ws) => Correct(ws, gs)

Terminates == <>(i > Len(ws))
=============================================================================
