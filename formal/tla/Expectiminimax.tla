----------------------------- MODULE Expectiminimax ------------------------------
(***************************************************************************)
(* expectiminimax_pruned on the tree                                       *)
(*   [[((1,a),(1,b)), c], [((1,d),(1,e)), f]]                              *)
(* (root max over two min nodes, each a unit-weight chance node and a      *)
(* leaf), checked against the plain expectiminimax definition for every    *)
(* leaf in Leaves. All values here are doubled (2x the true value) so      *)
(* chance averages stay integral.                                          *)
(*                                                                         *)
(*   chance node: its children in full, their average, whatever the window *)
(*   min node (window A, B): best = B; best = min(best, child);            *)
(*     if best <= A: return A                                              *)
(*   root max: best = Lo; best = max(best, child(best, Hi));               *)
(*     if best >= Hi: return Hi                                            *)
(* Lo and Hi stand for -inf and inf: beyond every doubled leaf.            *)
(*                                                                         *)
(* ChanceMax = TRUE is expectiminimax_chancemax_decoy: a chance node       *)
(* returns the max child (Expectiminimax_decoy.cfg). FixedBounds = TRUE is *)
(* expectiminimax_fixedbounds_decoy: Lo = -6, Hi = 6 (leaves in -3..3) and *)
(* a chance node cut by them (Expectiminimax_fixedbounds_decoy.cfg). The   *)
(* model had leaves in -3..3 only, so it did not find that bug. The        *)
(* unnormalised decoy is a plain scan, checked in Python.                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS ChanceMax, FixedBounds

Leaves == {-4, -1, 0, 2, 4}
Lo == IF FixedBounds THEN -6 ELSE -100
Hi == IF FixedBounds THEN 6 ELSE 100

Max2(x, y) == IF x > y THEN x ELSE y
Min2(x, y) == IF x < y THEN x ELSE y

\* the plain definition, doubled: 2 * max(min(avg(a,b), c), min(avg(d,e), f))
Oracle2(a, b, c, d, e, f) == Max2(Min2(a + b, 2 * c), Min2(d + e, 2 * f))

\* one chance node over doubled leaves x1, x2, window [A, B] (doubled)
Chance2(x1, x2, A, B) ==
    IF ChanceMax THEN Max2(x1, x2)
    ELSE IF ~FixedBounds THEN (x1 + x2) \div 2
    ELSE IF x1 <= 2 * A - Hi THEN A
    ELSE IF x1 >= 2 * B - Lo THEN B
    ELSE IF x2 <= 2 * A - x1 THEN A
    ELSE IF x2 >= 2 * B - x1 THEN B
    ELSE (x1 + x2) \div 2

\* a min node over (chance of x1, x2) and leaf y, all doubled
MinNode(x1, x2, y, A, B) ==
    LET best1 == Min2(B, Chance2(x1, x2, A, B))
        best2 == Min2(best1, y)
    IN IF best1 <= A \/ best2 <= A THEN A ELSE best2

Rec(a, b, c, d, e, f) ==
    LET best1 == Max2(Lo, MinNode(2 * a, 2 * b, 2 * c, Lo, Hi))
        best2 == Max2(best1, MinNode(2 * d, 2 * e, 2 * f, best1, Hi))
    IN IF best1 >= Hi \/ best2 >= Hi THEN Hi ELSE best2

VARIABLES a, b, c, d, e, f, result, done
leaves == <<a, b, c, d, e, f>>
vars == <<leaves, result, done>>

Init ==
    /\ a \in Leaves
    /\ b \in Leaves
    /\ c \in Leaves
    /\ d \in Leaves
    /\ e \in Leaves
    /\ f \in Leaves
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Rec(a, b, c, d, e, f)
    /\ done' = TRUE
    /\ UNCHANGED leaves

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ \A i \in 1..6 : leaves[i] \in Leaves
    /\ result \in Lo..Hi
    /\ done \in BOOLEAN

FinalCorrect == done => result = Oracle2(a, b, c, d, e, f)

Terminates == <>(done)
=============================================================================
