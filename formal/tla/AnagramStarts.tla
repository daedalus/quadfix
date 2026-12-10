---------------------------- MODULE AnagramStarts ---------------------------
(***************************************************************************)
(* anagram_starts_sliding from library.toml (str path) as a state machine, *)
(* checked against the `anagram_starts` specification on every text of     *)
(* length <= MaxLen and pattern of length <= MaxPat over Vals. Positions   *)
(* are 1-based. The two set-up loops (delta from p and from the first      *)
(* window, then off) are folded into Init.                                 *)
(*                                                                         *)
(*   for i in range(m, n):                                                 *)
(*       for c, step in ((s[i], 1), (s[i - m], -1)):                       *)
(*           off -= delta[c] != 0; delta[c] += step; off += delta[c] != 0  *)
(*       if off == 0: out.append(i - m + 1)                                *)
(*                                                                         *)
(* Decoy = TRUE is anagram_starts_set_decoy: a window matches when its set *)
(* of characters equals p's (AnagramStarts_decoy.cfg).                     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxPat, Decoy

Vals == 1..2

Texts(len) == UNION { [1..n -> Vals] : n \in 0..len }

Count(s, lo, hi, c) == Cardinality({ q \in lo..hi : s[q] = c })
Chars(s, lo, hi) == { s[q] : q \in lo..hi }

\* window [w, w + m - 1] of s against p: equal counts (the decoy: equal sets)
Match(s, p, w) == IF Decoy THEN Chars(s, w, w + Len(p) - 1) = Chars(p, 1, Len(p))
                  ELSE \A c \in Vals : Count(s, w, w + Len(p) - 1, c) = Count(p, 1, Len(p), c)

\* oracle_anagram_starts: every start whose window holds each character as often as p
Oracle(s, p) == { w \in 1..(Len(s) - Len(p) + 1) : \A c \in Vals :
                    Count(s, w, w + Len(p) - 1, c) = Count(p, 1, Len(p), c) }

Off(d) == Cardinality({ c \in Vals : d[c] # 0 })

VARIABLES s, p, i, delta, off, out
vars == <<s, p, i, delta, off, out>>

Init ==
    /\ s \in Texts(MaxLen)
    /\ p \in Texts(MaxPat)
    /\ i = Len(p) + 1
    \* a pattern longer than the text never slides: the first window is then empty
    /\ delta = [c \in Vals |-> Count(s, 1, IF Len(p) <= Len(s) THEN Len(p) ELSE 0, c) - Count(p, 1, Len(p), c)]
    /\ off = Off(delta)
    /\ out = IF Len(p) <= Len(s) /\ (IF Decoy THEN Match(s, p, 1) ELSE off = 0) THEN {1} ELSE {}

\* slide: s[i] enters, s[i - m] leaves (the decoy compares the window's set instead)
Step ==
    /\ Len(p) <= Len(s) /\ i <= Len(s)
    /\ LET d1 == [delta EXCEPT ![s[i]] = @ + 1]
           d2 == [d1 EXCEPT ![s[i - Len(p)]] = @ - 1]
           w == i - Len(p) + 1
       IN /\ delta' = d2
          /\ off' = Off(d2)
          /\ out' = IF (IF Decoy THEN Match(s, p, w) ELSE Off(d2) = 0) THEN out \cup {w} ELSE out
    /\ i' = i + 1
    /\ UNCHANGED <<s, p>>

Finished == Len(p) > Len(s) \/ i > Len(s)

Done == Finished /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == s \in Texts(MaxLen) /\ p \in Texts(MaxPat) /\ off \in 0..2

\* delta is the window ending before i minus p, and off counts its nonzero entries
DeltaWindow == Len(p) <= Len(s) =>
    \A c \in Vals : delta[c] = Count(s, i - Len(p), i - 1, c) - Count(p, 1, Len(p), c)
OffCounts == off = Off(delta)

FinalCorrect == Finished => out = Oracle(s, p)

Terminates == <>Finished
=============================================================================
