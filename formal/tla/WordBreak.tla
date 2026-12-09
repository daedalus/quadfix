------------------------------ MODULE WordBreak ------------------------------
(***************************************************************************)
(* word_break_dp from library.toml as a state machine, checked against     *)
(* the `word_break` specification (oracle_word_break) on the fixed string  *)
(* of 4 characters over {0, 1} and a fixed 2-word dictionary.             *)
(*                                                                         *)
(*   reach = [k \in 0..4 |-> k = 0]                                        *)
(*   for i in 0..3:                                                          *)
(*       for w in words:                                                     *)
(*           if reach[i] and s[i:i+len(w)] = w: reach[i+len(w)] = TRUE     *)
(*   result = reach[4]                                                     *)
(*                                                                         *)
(* Characters and word letters are scalar constants (the cfg parser        *)
(* rejects sequence literals): K1..K4 for the string, L1/L2 word lengths,  *)
(* P1..P3 and Q1..Q2 word letters.                                         *)
(*                                                                         *)
(* Longest = TRUE is word_break_longest_decoy (longest word first): on     *)
(* "aaaa" with ["aaa", "aa"] it takes "aaa" and strands the last "a":      *)
(* False, the oracle is True (aa + aa). TLC should report a violation      *)
(* (WordBreak_decoy.cfg).                                                  *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS K1, K2, K3, K4, L1, L2, P1, P2, P3, Q1, Q2, Longest

CharAt(k) == CASE k = 0 -> K1 [] k = 1 -> K2 [] k = 2 -> K3 [] k = 3 -> K4
                   [] OTHER -> 9

WL(w) == IF w = 0 THEN L1 ELSE L2

WC(w, off) ==
    IF w = 0 THEN (CASE off = 0 -> P1 [] off = 1 -> P2 [] off = 2 -> P3
                   [] OTHER -> 9)
    ELSE (CASE off = 0 -> Q1 [] off = 1 -> Q2 [] OTHER -> 9)

Match(i, w) ==
    /\ i + WL(w) <= 4
    /\ \A off \in 0..WL(w) - 1 : CharAt(i + off) = WC(w, off)

\* positions reachable by segmenting a prefix of the string
RECURSIVE Reachable(_)
Reachable(j) ==
    j = 0 \/
    \E k \in 0..j - 1 : Reachable(k) /\
        \E w \in 0..1 : k + WL(w) = j /\ Match(k, w)

OracleBreak == Reachable(4)

VARIABLES i, widx, reach, result, pc
vars == <<i, widx, reach, result, pc>>

Init ==
    /\ i = 0
    /\ widx = 0
    /\ reach = [k \in 0..4 |-> IF k = 0 THEN 1 ELSE 0]
    /\ result = 0
    /\ pc = "run"

\* one dictionary word tried at the current position (reachable DP)
DpStep ==
    /\ IF widx < 2
       THEN /\ reach' = IF reach[i] = 1 /\ Match(i, widx)
                        THEN [k \in 0..4 |-> IF k = i + WL(widx) THEN 1 ELSE reach[k]]
                        ELSE reach
            /\ widx' = widx + 1
            /\ UNCHANGED <<i, result, pc>>
       ELSE /\ i' = i + 1
            /\ widx' = 0
            /\ UNCHANGED <<reach, result, pc>>

\* longest word first at the current position, longer word index 0 first
\* in the decoy cfg (L1 = 3 > L2 = 2); failure ends with result 0
GreedyStep ==
    IF i >= 4
    THEN /\ pc' = "done"
         /\ result' = 1
         /\ UNCHANGED <<i, widx, reach>>
    ELSE IF Match(i, 0)
         THEN /\ i' = i + L1
              /\ UNCHANGED <<widx, reach, result, pc>>
         ELSE IF Match(i, 1)
              THEN /\ i' = i + L2
                   /\ UNCHANGED <<widx, reach, result, pc>>
              ELSE /\ pc' = "done"
                   /\ result' = 0
                   /\ UNCHANGED <<i, widx, reach>>

FinishStep ==
    /\ pc' = "done"
    /\ result' = reach[4]
    /\ UNCHANGED <<i, widx, reach>>

Step ==
    /\ pc = "run"
    /\ IF Longest
       THEN GreedyStep
       ELSE IF i >= 4 THEN FinishStep ELSE DpStep

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 0..4
    /\ widx \in 0..2
    /\ reach \in [0..4 -> {0, 1}]
    /\ result \in {0, 1}
    /\ pc \in {"run", "done"}

\* every marked position is genuinely reachable
ReachSound == \A j \in 0..4 : reach[j] = 1 => Reachable(j)

\* Same answer as the oracle segmentation.
FinalCorrect ==
    pc = "done" =>
        result = IF OracleBreak THEN 1 ELSE 0

\* The scan never passes the end of the string.
Bounded == i <= 4

Terminates == <>(pc = "done")
=============================================================================
