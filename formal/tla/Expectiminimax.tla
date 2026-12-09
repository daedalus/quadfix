----------------------------- MODULE Expectiminimax ------------------------------
(***************************************************************************)
(* expectiminimax_pruned (star-minimax bound pruning) on the tree          *)
(* [((1,a),(1,b)), ((1,c),(1,d))] (root max, two chance children with     *)
(* unit weights over leaves), checked against the plain expectiminimax     *)
(* definition on every leaf assignment a,b,c,d in -3..3. All values here   *)
(* are doubled (2x the true value) so chance averages stay integral;       *)
(* windows, leaves and cutoffs scale along, comparisons included.          *)
(*                                                                         *)
(*   chance node (window [A,B], weights 1,1, leaves x1,x2):                *)
(*     ai = 2A - total - 6*rest, bi = 2B - total + 6*rest (per child);     *)
(*     child value <= ai -> return A; >= bi -> return B; else accumulate;  *)
(*     end: return total/2. 6 = 2*HI, -6 = 2*LO (impl bounds -3..3).       *)
(*   root max: best = -6; best = max(best, C1); if best >= 6: return 6;    *)
(*     best = max(best, C2(best, 6)); if best >= 6: return 6; return best  *)
(*                                                                         *)
(* ChanceMax = FALSE is expectiminimax_pruned. ChanceMax = TRUE is         *)
(* expectiminimax_chancemax_decoy: a chance node returns the max child     *)
(* (Expectiminimax_decoy.cfg). The unnormalised decoy is a plain scan,      *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS ChanceMax

Max2(x, y) == IF x > y THEN x ELSE y

\* the plain definition, doubled: 2 * max(avg(a,b), avg(c,d))
Oracle2(a, b, c, d) == Max2(a + b, c + d)

\* one chance node over leaves x1, x2 (already doubled), window [A, B]
\* (doubled); the pruned impl, or chance-as-max when ChanceMax. The child
\* windows are clamped to [-6, 6] in the impl, but leaf children ignore
\* the window, so only the unclamped ai/bi cutoffs below matter here.
Chance2(x1, x2, A, B) ==
    IF ChanceMax THEN Max2(x1, x2)
    ELSE LET ai1 == 2 * A - 6
             bi1 == 2 * B + 6
         IN IF x1 <= ai1 THEN A
            ELSE IF x1 >= bi1 THEN B
            ELSE LET ai2 == 2 * A - x1
                     bi2 == 2 * B - x1
                 IN IF x2 <= ai2 THEN A
                    ELSE IF x2 >= bi2 THEN B
                    ELSE (x1 + x2) \div 2

\* rec at the root max node with window [-6, 6], children unrolled
Rec(a, b, c, d) ==
    LET best1 == Max2(-6, Chance2(2 * a, 2 * b, -6, 6))
    IN IF best1 >= 6 THEN 6
       ELSE LET best2 == Max2(best1, Chance2(2 * c, 2 * d, best1, 6))
            IN IF best2 >= 6 THEN 6 ELSE best2

VARIABLES a, b, c, d, result, done
vars == <<a, b, c, d, result, done>>

Init ==
    /\ a \in -3..3
    /\ b \in -3..3
    /\ c \in -3..3
    /\ d \in -3..3
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Rec(a, b, c, d)
    /\ done' = TRUE
    /\ UNCHANGED <<a, b, c, d>>

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ a \in -3..3
    /\ b \in -3..3
    /\ c \in -3..3
    /\ d \in -3..3
    /\ result \in -6..6
    /\ done \in BOOLEAN

FinalCorrect == done => result = Oracle2(a, b, c, d)

Terminates == <>(done)
=============================================================================
