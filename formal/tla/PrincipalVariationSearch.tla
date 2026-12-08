---------------------------- MODULE PrincipalVariationSearch ------------------------------
(***************************************************************************)
(* pvs_plain from library.toml on small complete game trees,               *)
(* checked against the clamped-value definition on every tree. A tree is   *)
(* its leaves in order: 1 leaf (the whole tree is one score) or 4 leaves   *)
(* (depth 2), values in -1..2, window [Alpha0, Beta0]. Root maximises.     *)
(*                                                                         *)
(*   rec(node, is_max, a, b):                                              *)
(*     leaf -> its score                                                   *)
(*     max: v = rec(left, false, a, b); a = max(a, v); if a >= b: return b *)
(*          v = rec(right, false, a, a+1)  \* null window                  *)
(*          if a < v < b: v = rec(right, false, a, b)  \* re-search        *)
(*          a = max(a, v); if a >= b: return b; return a                   *)
(*     min: symmetric, null window (b-1, b)                                *)
(*   result = max(alpha, min(beta, rec(tree, true, alpha, beta)))          *)
(*                                                                         *)
(* NoResearch = FALSE is pvs_plain (the re-search pass runs).              *)
(* NoResearch = TRUE is pvs_no_research_decoy: a null-window score is      *)
(* taken at face value, so a child that fails high through its null       *)
(* window is under-scored (PrincipalVariationSearch_decoy.cfg).            *)
(* pvs_search only reorders children; it returns the same values,          *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Alpha0, Beta0, NoResearch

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

\* rec of pvs_plain (NoResearch = FALSE) or the no-research decoy (TRUE);
\* the two children are unrolled: left child full window, right child
\* null window then (unless NoResearch) a full-window re-search
RECURSIVE Rec(_, _, _, _, _, _)
Rec(sq, lo, len, isMax, a, b) ==
    IF len = 1 THEN sq[lo]
    ELSE LET h == len \div 2
         IN IF isMax
            THEN LET a1 == Max2(a, Rec(sq, lo, h, FALSE, a, b))
                 IN IF a1 >= b THEN b
                    ELSE LET v2null == Rec(sq, lo + h, h, FALSE, a1, a1 + 1)
                             v2 == IF NoResearch THEN v2null
                                   ELSE IF a1 < v2null /\ v2null < b
                                        THEN Rec(sq, lo + h, h, FALSE, a1, b)
                                        ELSE v2null
                             a2 == Max2(a1, v2)
                         IN IF a2 >= b THEN b ELSE a2
            ELSE LET b1 == Min2(b, Rec(sq, lo, h, TRUE, a, b))
                 IN IF b1 <= a THEN a
                    ELSE LET v2null == Rec(sq, lo + h, h, TRUE, b1 - 1, b1)
                             v2 == IF NoResearch THEN v2null
                                   ELSE IF a < v2null /\ v2null < b1
                                        THEN Rec(sq, lo + h, h, TRUE, a, b1)
                                        ELSE v2null
                             b2 == Min2(b1, v2)
                         IN IF b2 <= a THEN a ELSE b2

Result == Max2(Alpha0, Min2(Beta0, Rec(s, 1, nleaves, TRUE, Alpha0, Beta0)))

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
