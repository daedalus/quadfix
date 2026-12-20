----------------------- MODULE PellMinX -----------------------
(***************************************************************************)
(* pell_convergents as a state machine: one transition walks the (m, d, a) *)
(* recurrence of sqrt(D) one term and updates the convergent h2/k2; done   *)
(* when h2^2 - D k2^2 = 1. The expected answer is PellX(D), defined         *)
(* independently by the y-scan of the reference (y = 1, 2, ... until        *)
(* 1 + D y^2 is a square).                                                  *)
(* Mode = "even" is pell_even_decoy (the convergent at index period - 1     *)
(* without checking it solves +1: an odd period returns the -1 solution)    *)
(* and Mode = "extra" is pell_extra_decoy (index period, one term too far): *)
(* both should violate FinalCorrect.                                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxD, Mode

SqrtFloor(n) == CHOOSE r \in 0..n : r * r <= n /\ (r + 1) * (r + 1) > n

NextState(d, s) ==
    LET m2 == s[2] * s[3] - s[1]
        d2 == (d - m2 * m2) \div s[2]
        a2 == (SqrtFloor(d) + m2) \div d2
    IN <<m2, d2, a2>>

\* the reference's y-scan: x at the first y with 1 + D y^2 a square
RECURSIVE YScan(_, _)
YScan(d, y) ==
    LET t == d * y * y + 1
        x == SqrtFloor(t)
    IN IF x * x = t THEN x ELSE YScan(d, y + 1)

PellX(d) == YScan(d, 1)

VARIABLES d, m, dd, a, h1, h2, k1, k2, p, steps, pc
vars == <<d, m, dd, a, h1, h2, k1, k2, p, steps, pc>>

Init ==
    /\ d \in {q \in 2..MaxD : SqrtFloor(q) * SqrtFloor(q) # q}
    /\ m = 0 /\ dd = 1 /\ a = SqrtFloor(d)
    /\ h1 = 1 /\ h2 = SqrtFloor(d) /\ k1 = 0 /\ k2 = 1
    /\ p = 0 /\ steps = 0
    /\ pc = IF Mode = "convergents" THEN "walk" ELSE "period"

\* pell_convergents: one recurrence term and one convergent update per step
WalkStep ==
    /\ pc = "walk"
    /\ LET s == NextState(d, <<m, dd, a>>)
       IN /\ m' = s[1] /\ dd' = s[2] /\ a' = s[3]
          /\ h1' = h2 /\ h2' = a' * h2 + h1
          /\ k1' = k2 /\ k2' = a' * k2 + k1
          /\ steps' = steps + 1
    /\ IF h2' * h2' - d * k2' * k2' = 1
       THEN pc' = "done"
       ELSE pc' = "walk"
    /\ UNCHANGED <<d, p>>

\* the decoys: count the period first
PeriodStep ==
    /\ pc = "period"
    /\ LET s == NextState(d, <<m, dd, a>>)
       IN /\ m' = s[1] /\ dd' = s[2] /\ a' = s[3]
          /\ p' = p + 1
    /\ IF a' = 2 * SqrtFloor(d)
       THEN pc' = "conv"
       ELSE pc' = "period"
    /\ UNCHANGED <<d, h1, h2, k1, k2, steps>>

\* then rebuild the (p - 1)-th (Mode = "even") or p-th (Mode = "extra")
\* convergent from the initial state
ConvStep ==
    /\ pc = "conv"
    /\ IF steps < p - (IF Mode = "extra" THEN 0 ELSE 1)
       THEN /\ LET s == NextState(d, <<m, dd, a>>)
              IN /\ m' = s[1] /\ dd' = s[2] /\ a' = s[3]
                 /\ h1' = h2 /\ h2' = a' * h2 + h1
                 /\ k1' = k2 /\ k2' = a' * k2 + k1
                 /\ steps' = steps + 1
              /\ pc' = "conv"
              /\ UNCHANGED <<d, p>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<d, m, dd, a, h1, h2, k1, k2, p, steps>>

Finish == pc = "done" /\ UNCHANGED vars

Step == WalkStep \/ PeriodStep \/ ConvStep
Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

TypeOK ==
    /\ pc \in {"walk", "period", "conv", "done"}
    /\ h2 >= 0 /\ k2 >= 1

\* consecutive convergents: the determinant is +-1
Det1 ==
    \E e \in {-1, 1} : h2 * k1 - k2 * h1 = e

FinalCorrect == pc = "done" => h2 = PellX(d)

Terminates == <>(pc = "done")
=============================================================================
