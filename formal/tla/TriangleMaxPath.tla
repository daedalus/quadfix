-------------------------- MODULE TriangleMaxPath --------------------------
(***************************************************************************)
(* tri_rows as a state machine: best starts as the last row; each step     *)
(* folds row i into it, best'[j] = row[j] + max(best[j], best[j + 1]).     *)
(* Checked against the oracle (the largest sum over every path of right    *)
(* steps) for every triangle of <= MaxRows rows over Vals.                 *)
(* Mode = "greedy" is tri_greedy_decoy (the larger child each step),       *)
(* Mode = "rowmax" tri_rowmax_decoy (each row's maximum): TLC should       *)
(* report a violation of FinalCorrect.                                     *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxRows, Vals, Mode

\* a triangle: row i (1-based) has i entries
Tri(n) == [1..n -> UNION {[1..k -> Vals] : k \in 1..n}]
IsTri(t, n) == \A i \in 1..n : DOMAIN t[i] = 1..i
AllTris == {t \in UNION {Tri(n) : n \in 0..MaxRows} : IsTri(t, Len(t))}

Max2(a, b) == IF a >= b THEN a ELSE b

\* the sum along the path whose step into row i + 1 is s[i] (0 stay, 1 right)
RECURSIVE PathSum(_, _, _, _)
PathSum(t, s, i, j) ==
    IF i = Len(t) THEN t[i][j]
    ELSE t[i][j] + PathSum(t, s, i + 1, j + s[i])

Oracle(t) ==
    IF Len(t) = 0 THEN 0
    ELSE LET sums == {PathSum(t, s, 1, 1) : s \in [1..(Len(t) - 1) -> {0, 1}]}
         IN CHOOSE m \in sums : \A x \in sums : x <= m

RECURSIVE Greedy(_, _, _)
Greedy(t, i, j) ==
    IF i = Len(t) THEN t[i][j]
    ELSE LET nj == IF t[i + 1][j + 1] > t[i + 1][j] THEN j + 1 ELSE j
         IN t[i][j] + Greedy(t, i + 1, nj)

RowMax(r) == CHOOSE m \in {r[k] : k \in DOMAIN r} : \A k \in DOMAIN r : r[k] <= m
RECURSIVE SumRowMax(_, _)
SumRowMax(t, i) == IF i > Len(t) THEN 0 ELSE RowMax(t[i]) + SumRowMax(t, i + 1)

VARIABLES t, best, i, out, pc
vars == <<t, best, i, out, pc>>

Init ==
    /\ t \in AllTris
    /\ best = IF Len(t) = 0 THEN <<>> ELSE t[Len(t)]
    /\ i = Len(t) - 1
    /\ out = 0
    /\ pc = IF Mode = "rows" THEN "fold" ELSE "decoy"

\* fold row i into best (one row per step); past the top: the answer
Fold ==
    /\ pc = "fold"
    /\ IF i >= 1
       THEN /\ best' = [j \in 1..i |-> t[i][j] + Max2(best[j], best[j + 1])]
            /\ i' = i - 1
            /\ UNCHANGED <<out, pc>>
       ELSE /\ out' = IF Len(t) = 0 THEN 0 ELSE best[1]
            /\ pc' = "done"
            /\ UNCHANGED <<best, i>>
    /\ UNCHANGED t

Decoy ==
    /\ pc = "decoy"
    /\ out' = IF Len(t) = 0 THEN 0
              ELSE IF Mode = "greedy" THEN Greedy(t, 1, 1) ELSE SumRowMax(t, 1)
    /\ pc' = "done"
    /\ UNCHANGED <<t, best, i>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Fold \/ Decoy \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Fold \/ Decoy)

-----------------------------------------------------------------------------
TypeOK ==
    /\ t \in AllTris
    /\ i \in -1..MaxRows
    /\ pc \in {"fold", "decoy", "done"}

\* the best sum from (r, j) down: what best[j] must hold once rows below r are folded
RECURSIVE Below(_, _, _)
Below(tt, r, j) ==
    IF r = Len(tt) THEN tt[r][j]
    ELSE tt[r][j] + Max2(Below(tt, r + 1, j), Below(tt, r + 1, j + 1))

\* mid-fold, best[j] is the best path sum from row i + 1, column j
Inv == pc = "fold" /\ Len(t) > 0 =>
    /\ DOMAIN best = 1..(i + 1)
    /\ \A j \in 1..(i + 1) : best[j] = Below(t, i + 1, j)

FinalCorrect == pc = "done" => out = Oracle(t)

Terminates == <>(pc = "done")
=============================================================================
