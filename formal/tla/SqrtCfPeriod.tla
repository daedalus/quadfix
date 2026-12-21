----------------------- MODULE SqrtCfPeriod -----------------------
(***************************************************************************)
(* scf_recur as a state machine: one transition per term of the exact      *)
(* (m, d, a) recurrence of the continued fraction of sqrt(n), done when    *)
(* a = 2 a0 (the periodic part ends there). The expected answer is         *)
(* compared against Period(n), defined independently as the first return   *)
(* of the (m, d, a) state to its value after one step.                     *)
(* Mode = "half" is scf_halfwindow_decoy: the period read as the smallest  *)
(* block length that tiles only the first half of the first 16 terms       *)
(* (p64_large's find_period2): the nine 1s of sqrt(819) read as period 1.  *)
(* The float64 decoy has no integer model.                                 *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Mode

SqrtFloor(n) == CHOOSE r \in 0..n : r * r <= n /\ (r + 1) * (r + 1) > n

\* the state after one step from <<m, d, a>>
NextState(n, s) ==
    LET m2 == s[2] * s[3] - s[1]
        d2 == (n - m2 * m2) \div s[2]
        a2 == (SqrtFloor(n) + m2) \div d2
    IN <<m2, d2, a2>>

\* the period: steps until the state first returns to its value after one
\* step (the expansion of a quadratic irrational is purely periodic)
RECURSIVE FirstReturn(_, _, _)
FirstReturn(n, s, s1) ==
    LET s2 == NextState(n, s)
    IN IF s2 = s1 THEN 1 ELSE 1 + FirstReturn(n, s2, s1)

Period(n) == FirstReturn(n, NextState(n, <<0, 1, SqrtFloor(n)>>), NextState(n, <<0, 1, SqrtFloor(n)>>))

\* the a of the state after k steps (a_0 = a0; Term(n, k) = a_k)
RECURSIVE StateAfter(_, _)
StateAfter(n, k) == IF k = 0 THEN <<0, 1, SqrtFloor(n)>> ELSE NextState(n, StateAfter(n, k - 1))

Term(n, k) == StateAfter(n, k)[3]

\* the smallest block length whose first half-window of the 16-term prefix
\* matches block zero (blocks include a partial tail, which never compares
\* equal to a full block); the true period when none matches (the doubling goes on)
HalfWin(n, i) ==
    \A k \in 1..(((16 + i - 1) \div i) \div 2) :
        /\ k * i + i <= 16
        /\ \A t \in 1..i : Term(n, k * i + t) = Term(n, t)

DecoyPeriod(n) ==
    LET cands == {i \in 1..8 : HalfWin(n, i)}
    IN IF cands = {} THEN Period(n)
       ELSE CHOOSE v \in cands : \A w \in cands : v <= w

Answer(n) == IF Mode = "half" THEN DecoyPeriod(n) ELSE Period(n)

VARIABLES n, m, d, a, steps, pc
vars == <<n, m, d, a, steps, pc>>

Init ==
    /\ n \in {k \in 2..MaxN : SqrtFloor(k) * SqrtFloor(k) # k}
    /\ m = 0
    /\ d = 1
    /\ a = SqrtFloor(n)
    /\ steps = 0
    /\ pc = "walk"

\* one term of the exact recurrence
Step ==
    /\ pc = "walk"
    /\ LET s == NextState(n, <<m, d, a>>)
       IN /\ m' = s[1]
          /\ d' = s[2]
          /\ a' = s[3]
          /\ steps' = steps + 1
    /\ IF a' = 2 * SqrtFloor(n)
       THEN pc' = "done"
       ELSE pc' = "walk"
    /\ UNCHANGED n

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

TypeOK ==
    /\ pc \in {"walk", "done"}
    /\ (pc = "walk" => a # 2 * SqrtFloor(n))
    /\ steps \in 0..Period(n)

\* the state is a legal complete-quotient state and a is its floor
PartialCorrect ==
    /\ (n - m * m) % d = 0
    /\ m * m < n
    /\ a = (SqrtFloor(n) + m) \div d

FinalCorrect == pc = "done" => steps = Answer(n)

Terminates == <>(pc = "done")
=============================================================================
