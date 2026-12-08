---------------------------- MODULE Alphabeta ------------------------------
(***************************************************************************)
(* alphabeta_plain from library.toml on small complete game trees,         *)
(* checked against the clamped-value definition on every tree. A tree is   *)
(* its leaves in order: 1 leaf (the whole tree is one score) or 4 leaves   *)
(* (depth 2), values in -1..2, window [Alpha0, Beta0]. Root maximises.     *)
(*                                                                         *)
(*   rec(node, is_max, a, b):                                              *)
(*     leaf -> its score                                                   *)
(*     max: a = max(a, rec(left, false, a, b)); if a >= b: return b;        *)
(*          a = max(a, rec(right, false, a, b)); if a >= b: return b;       *)
(*          return a                                                       *)
(*     min: symmetric                                                      *)
(*   result = max(alpha, min(beta, rec(tree, true, alpha, beta)))          *)
(*                                                                         *)
(* FailSoft = FALSE is alphabeta_plain (fail-hard: cutoffs return the       *)
(* bound; the outer clamp covers the root-leaf case). FailSoft = TRUE is   *)
(* alphabeta_badbound_decoy: cutoffs return the best value found and there  *)
(* is no outer clamp, so returns escape the window (Alphabeta_decoy.cfg).   *)
(* alphabeta_ordered only reorders children; it returns the same values,   *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Alpha0, Beta0, FailSoft

Values == {-1, 0, 1, 2}

VARIABLES s, nleaves, result, done
vars == <<s, nleaves, result, done>>

\* the plain definition (oracle_minimax), root a max node
RECURSIVE OracleVal(_, _, _, _)
OracleVal(sq, lo, len, isMax) ==
    IF len = 1 THEN sq[lo]
    ELSE LET h == len \div 2
             a == OracleVal(sq, lo, h, ~isMax)
             b == OracleVal(sq, lo + h, h, ~isMax)
         IN IF isMax THEN IF a > b THEN a ELSE b
            ELSE IF a < b THEN a ELSE b

Clamped == IF Alpha0 > OracleVal(s, 1, nleaves, TRUE) THEN Alpha0
           ELSE IF Beta0 < OracleVal(s, 1, nleaves, TRUE) THEN Beta0
           ELSE OracleVal(s, 1, nleaves, TRUE)

Max2(x, y) == IF x > y THEN x ELSE y
Min2(x, y) == IF x < y THEN x ELSE y

\* rec of alphabeta_plain (FailSoft = FALSE) or the badbound decoy (TRUE);
\* the two children are unrolled: a1/b1 after the left child, a2/b2 at the end
RECURSIVE Rec(_, _, _, _, _, _)
Rec(sq, lo, len, isMax, a, b) ==
    IF len = 1 THEN sq[lo]
    ELSE LET h == len \div 2
         IN IF isMax
            THEN LET a1 == Max2(a, Rec(sq, lo, h, FALSE, a, b))
                 IN IF a1 >= b THEN IF FailSoft THEN a1 ELSE b
                    ELSE LET a2 == Max2(a1, Rec(sq, lo + h, h, FALSE, a1, b))
                         IN IF FailSoft THEN a2
                            ELSE IF a2 >= b THEN b ELSE a2
            ELSE LET b1 == Min2(b, Rec(sq, lo, h, TRUE, a, b))
                 IN IF b1 <= a THEN IF FailSoft THEN b1 ELSE a
                    ELSE LET b2 == Min2(b1, Rec(sq, lo + h, h, TRUE, a, b1))
                         IN IF FailSoft THEN b2
                            ELSE IF b2 <= a THEN a ELSE b2

Result == IF FailSoft THEN Rec(s, 1, nleaves, TRUE, Alpha0, Beta0)
          ELSE Max2(Alpha0, Min2(Beta0, Rec(s, 1, nleaves, TRUE, Alpha0, Beta0)))

Init ==
    /\ nleaves \in {1, 4}
    /\ s \in [1..nleaves -> Values]
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Result
    /\ done' = TRUE
    /\ UNCHANGED <<s, nleaves>>

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ s \in [1..nleaves -> Values]
    /\ nleaves \in {1, 4}
    /\ result \in -1..2
    /\ done \in BOOLEAN

FinalCorrect == done => result = Clamped

Terminates == <>(done)
=============================================================================
