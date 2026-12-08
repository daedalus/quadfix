---------------------------- MODULE LongestUnique -----------------------------
(***************************************************************************)
(* unique_sliding from library.toml as a state machine, checked against    *)
(* the `longest_unique` specification on every string over {1, 2, 3} of    *)
(* length <= MaxLen.                                                       *)
(*                                                                         *)
(*   last = {};  best = left = 0                                           *)
(*   for right, c in enumerate(s):                                         *)
(*       if c in last and last[c] >= left: left = last[c] + 1              *)
(*       last[c] = right;  best = max(best, right - left + 1)              *)
(*                                                                         *)
(* Positions are 1-based and last[c] = 0 means unseen, so `c in last and   *)
(* last[c] >= left` is `last[c] >= left` (left >= 1).                      *)
(*                                                                         *)
(* Decoy = FALSE is unique_sliding. Decoy = TRUE is unique_left_back_decoy:*)
(* left jumps to any earlier sighting, even one behind it                  *)
(* (LongestUnique_decoy.cfg). The restart decoy is checked in Python.      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Decoy

Alpha == 1..3

Inputs == UNION { [1..n -> Alpha] : n \in 0..MaxLen }

Max2(x, y) == IF x > y THEN x ELSE y
Distinct(w) == Cardinality({ w[j] : j \in 1..Len(w) }) = Len(w)

\* oracle_longest_unique over the prefix s[1..m]
Oracle(s, m) ==
    LET L == { q - p + 1 : <<p, q>> \in { x \in (1..m) \X (1..m) : x[1] <= x[2] /\ Distinct(SubSeq(s, x[1], x[2])) } }
    IN IF L = {} THEN 0 ELSE CHOOSE v \in L : \A w \in L : w <= v

VARIABLES s, i, left, last, best
vars == <<s, i, left, last, best>>

Init ==
    /\ s \in Inputs
    /\ i = 1
    /\ left = 1
    /\ last = [c \in Alpha |-> 0]
    /\ best = 0

Seen(c) == IF Decoy THEN last[c] > 0 ELSE last[c] >= left

Step ==
    /\ i <= Len(s)
    /\ LET c == s[i]
           nl == IF Seen(c) THEN last[c] + 1 ELSE left
       IN /\ left' = nl
          /\ last' = [last EXCEPT ![c] = i]
          /\ best' = Max2(best, i - nl + 1)
    /\ i' = i + 1
    /\ UNCHANGED s

Done == i > Len(s) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ left \in 1..(MaxLen + 2)

\* last[c] = the latest position of c in the prefix, 0 when absent
LastIsLatest == \A c \in Alpha :
    last[c] = IF \E j \in 1..(i - 1) : s[j] = c
              THEN CHOOSE m \in 1..(i - 1) : s[m] = c /\ \A j \in (m + 1)..(i - 1) : s[j] # c
              ELSE 0

\* the window s[left..i-1] has no repeat, and left is the smallest such start
WindowDistinct == Distinct(SubSeq(s, left, i - 1))
LeftIsMinimal == left > 1 /\ i > 1 => ~Distinct(SubSeq(s, left - 1, i - 1))

BestIsOracle == best = Oracle(s, i - 1)

FinalCorrect == i > Len(s) => best = Oracle(s, Len(s))

Terminates == <>(i > Len(s))
=============================================================================
