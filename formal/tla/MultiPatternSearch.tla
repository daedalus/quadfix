------------------------ MODULE MultiPatternSearch ----------------------------
(***************************************************************************)
(* multi_pattern_aho from library.toml as a goto-trie automaton, checked    *)
(* against the multi_pattern_search specification (the every-occurrence    *)
(* oracle below) for every binary text of length <= MaxLen and every set   *)
(* of non-empty binary patterns of length <= MaxPatLen.                    *)
(*                                                                         *)
(* Skip = 0 (the automaton):                                               *)
(*   Pref = the trie: every prefix of a pattern, the empty word included   *)
(*   node = the longest element of Pref that is a suffix of the text read  *)
(*   so far (the goto/fail walk); per position the hits are the patterns   *)
(*   that are suffixes of node (the flattened output chains)               *)
(*                                                                         *)
(* Skip = 1 (multi_pattern_skip_decoy, modelled exactly): every pattern    *)
(* scanned on its own; after a hit the scan resumes after the hit's end,   *)
(* so an occurrence overlapping it is never seen. TLC should report a      *)
(* violation (MultiPatternSearch_decoy.cfg): s = "000" with pattern "00"   *)
(* emits only <<1, "00">>, not <<1, "00">> and <<2, "00">>.                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, MaxPatLen, Skip

VARIABLES s, n, pats, i, node, cur, rem, j, out, pc
vars == <<s, n, pats, i, node, cur, rem, j, out, pc>>

\* every non-empty binary string of length <= MaxPatLen
AllPats == UNION { [1..l -> 0..1] : l \in 1..MaxPatLen }

\* the trie: every prefix of a pattern (the empty word included)
Pref ==
    {<<>>} \cup {w \in AllPats :
        \E q \in pats : \E r \in [1..Len(q) - Len(w) -> 0..1] : q = w \circ r}

\* u is a suffix of t
IsSuffix(u, t) ==
    \E q \in [1..Len(t) - Len(u) -> 0..1] : t = q \circ u

\* the goto/fail step: the longest trie word that is a suffix of u + c
NextNode(u, c) ==
    CHOOSE w \in {v \in Pref : IsSuffix(v, u \circ <<c>>)} :
        \A v \in {v \in Pref : IsSuffix(v, u \circ <<c>>)} : Len(v) <= Len(w)

\* the output chain of u: the patterns that are suffixes of u
Hits(u) == {w \in pats : IsSuffix(w, u)}

\* the oracle: every occurrence of every pattern, 1-based starts
Occurs(w) ==
    {st \in 1..n : st + Len(w) - 1 <= n /\ \A t \in 1..Len(w) : s[st + t - 1] = w[t]}

OccurPairs(w) == {<<st, w>> : st \in Occurs(w)}

OracleOut == UNION { OccurPairs(w) : w \in pats }

Init ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ pats \in SUBSET AllPats
    /\ i = 1
    /\ node = <<>>
    /\ cur = <<>>
    /\ rem = pats
    /\ j = 0
    /\ out = {}
    /\ pc = "scan"

\* the automaton (Skip = 0): consume s[i], follow goto/fail, emit the chains
Scan ==
    /\ Skip = 0
    /\ pc = "scan"
    /\ i <= n
    /\ LET
           m == NextNode(node, s[i])
           hits == Hits(m)
       IN /\ out' = out \cup {<<i - Len(w) + 1, w>> : w \in hits}
          /\ node' = m
          /\ i' = i + 1
          /\ UNCHANGED <<cur, rem, j>>
    /\ UNCHANGED <<s, n, pats, pc>>

Exit ==
    /\ Skip = 0
    /\ pc = "scan"
    /\ i > n
    /\ pc' = "done"
    /\ UNCHANGED <<s, n, pats, i, node, cur, rem, j, out>>

\* the decoy (Skip = 1), exactly the library's per-pattern scan: one pattern
\* at a time, after a hit the position resumes after the hit's end
PickPat ==
    /\ Skip = 1
    /\ pc = "scan"
    /\ cur = <<>>
    /\ rem # {}
    /\ cur' \in rem
    /\ rem' = rem \ {cur'}
    /\ j' = 0
    /\ UNCHANGED <<s, n, pats, i, node, out, pc>>

WalkPat ==
    /\ Skip = 1
    /\ pc = "scan"
    /\ cur # <<>>
    /\ IF j + Len(cur) > n
       THEN /\ cur' = <<>>
            /\ j' = 0
            /\ UNCHANGED <<rem, out>>
       ELSE IF \A t \in 1..Len(cur) : s[j + t] = cur[t]
            THEN /\ out' = out \cup {<<j + 1, cur>>}
                 /\ j' = j + Len(cur)
                 /\ UNCHANGED <<cur, rem>>
            ELSE /\ j' = j + 1
                 /\ UNCHANGED <<cur, rem, out>>
    /\ UNCHANGED <<s, n, pats, i, node, pc>>

Finish ==
    /\ Skip = 1
    /\ pc = "scan"
    /\ cur = <<>>
    /\ rem = {}
    /\ pc' = "done"
    /\ UNCHANGED <<s, n, pats, i, node, cur, rem, j, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == Scan \/ Exit \/ PickPat \/ WalkPat \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ pats \subseteq AllPats
    /\ i \in 1..(n + 1)
    /\ node \in Pref
    /\ cur \in pats \cup {<<>>}
    /\ rem \subseteq pats
    /\ j \in 0..(n + 1)
    /\ out \subseteq {<<st, w>> : w \in pats, st \in 1..n}
    /\ pc \in {"scan", "done"}

\* v is a suffix of the text read so far (s[1..i-1]), with the indices kept
\* inside 1..i-1
SuffixAt(v) ==
    /\ Len(v) <= i - 1
    /\ \A t \in 1..Len(v) : s[i - Len(v) - 1 + t] = v[t]

\* the automaton state: node is the LONGEST trie suffix of the text so far
NodeCorrect ==
    Skip = 0 =>
        /\ node \in Pref
        /\ SuffixAt(node)
        /\ \A v \in Pref : Len(v) <= Len(node) \/ ~SuffixAt(v)

\* every emitted pair is a true occurrence
EmittedCorrect ==
    \A p \in out :
        /\ p[2] \in pats
        /\ p[1] \in 1..n
        /\ p[1] + Len(p[2]) - 1 <= n
        /\ \A t \in 1..Len(p[2]) : s[p[1] + t - 1] = p[2][t]

\* Same result as the oracle.
FinalCorrect == pc = "done" => out = OracleOut

Terminates == <>(pc = "done")
=============================================================================
