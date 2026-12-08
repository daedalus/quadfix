----------------------------- MODULE Minimax ------------------------------
(***************************************************************************)
(* minimax_pruned from library.toml on complete binary game trees,         *)
(* checked against the plain minimax definition on every leaf assignment.  *)
(* A tree of depth MaxDepth is its 2^MaxDepth leaves in order; the root     *)
(* maximises, levels alternate. The bounds -10 and 10 stand for -inf/inf:  *)
(* leaf values lie in 0..1, so they never bind.                            *)
(*                                                                         *)
(*   rec(node, is_max, alpha, beta):                                       *)
(*     leaf -> its score                                                   *)
(*     max: best = alpha; for each child: best = max(best, rec(child,      *)
(*          false, best, beta)); if best >= beta: return best; return best *)
(*     min: symmetric with beta/alpha swapped                              *)
(*                                                                         *)
(* BadPrune = FALSE is minimax_pruned. BadPrune = TRUE is                  *)
(* minimax_badprune_decoy: a node returns on its first improvement         *)
(* instead of continuing (Minimax_decoy.cfg). The always-max decoy         *)
(* (minimax_alwaysmax_decoy) is a plain scan, checked in Python.           *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxDepth, BadPrune

NumLeaves == 2 ^ MaxDepth

Trees == [1..NumLeaves -> {0, 1}]

LoBound == -10
HiBound == 10

\* the plain definition (oracle_minimax)
RECURSIVE Oracle(_, _, _, _)
Oracle(s, lo, len, isMax) ==
    IF len = 1 THEN s[lo]
    ELSE LET h == len \div 2
             a == Oracle(s, lo, h, ~isMax)
             b == Oracle(s, lo + h, h, ~isMax)
         IN IF isMax THEN IF a > b THEN a ELSE b
            ELSE IF a < b THEN a ELSE b

\* rec of minimax_pruned (BadPrune = FALSE) or the bad-prune decoy (TRUE)
RECURSIVE Pruned(_, _, _, _, _, _)
Pruned(s, lo, len, isMax, alpha, beta) ==
    IF len = 1 THEN s[lo]
    ELSE LET h == len \div 2
         IN IF isMax
            THEN LET v1 == Pruned(s, lo, h, FALSE, alpha, beta)
                     best1 == IF v1 > alpha THEN v1 ELSE alpha
                 IN IF BadPrune /\ v1 > alpha THEN v1
                    ELSE IF best1 >= beta THEN best1
                    ELSE LET v2 == Pruned(s, lo + h, h, FALSE, best1, beta)
                         IN IF v2 > best1 THEN v2 ELSE best1
            ELSE LET v1 == Pruned(s, lo, h, TRUE, alpha, beta)
                     best1 == IF v1 < beta THEN v1 ELSE beta
                 IN IF BadPrune /\ v1 < beta THEN v1
                    ELSE IF best1 <= alpha THEN best1
                    ELSE LET v2 == Pruned(s, lo + h, h, TRUE, alpha, best1)
                         IN IF v2 < best1 THEN v2 ELSE best1

VARIABLES s, result, done
vars == <<s, result, done>>

Init ==
    /\ s \in Trees
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Pruned(s, 1, NumLeaves, TRUE, LoBound, HiBound)
    /\ done' = TRUE
    /\ UNCHANGED s

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

OracleVal == Oracle(s, 1, NumLeaves, TRUE)

TypeOK ==
    /\ s \in Trees
    /\ result \in -10..10
    /\ done \in BOOLEAN

FinalCorrect == done => result = OracleVal

Terminates == <>(done)
=============================================================================
