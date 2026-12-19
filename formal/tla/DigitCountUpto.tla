------------------------- MODULE DigitCountUpto -------------------------
(***************************************************************************)
(* dcu_positions as a state machine: one transition per digit position    *)
(* p = 10^k of n adds high * p (zero: (high - 1) * p, nothing once high = *)
(* 0), plus p if cur > d, plus low + 1 if cur = d. Checked against the     *)
(* oracle (how often digit d is written in 1..n) for every n in 0..MaxN   *)
(* and d in 0..9. The non-int and non-digit scan path is not modelled.    *)
(* Mode = "leadingzero" is dcu_leadingzero_decoy (zero counted like any   *)
(* digit), Mode = "exclusive" dcu_exclusive_decoy (1..n - 1): TLC should  *)
(* report a violation of FinalCorrect.                                    *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Mode

\* how often d is written in k (no leading zeros), counting only place values < p
RECURSIVE OccBelow(_, _, _)
OccBelow(k, d, p) ==
    IF k = 0 \/ p <= 1 THEN 0
    ELSE (IF k % 10 = d THEN 1 ELSE 0) + OccBelow(k \div 10, d, p \div 10)

\* the sum of f[k] over lo..hi, split in halves: depth log(hi - lo)
RECURSIVE SumRange(_, _, _)
SumRange(lo, hi, f) ==
    IF lo > hi THEN 0
    ELSE IF lo = hi THEN f[lo]
    ELSE LET mid == (lo + hi) \div 2 IN SumRange(lo, mid, f) + SumRange(mid + 1, hi, f)

Upto(n, d, p) == SumRange(1, n, [k \in 1..n |-> OccBelow(k, d, p)])

\* every position of every k <= MaxN lies below 10^4
Full == 10000
Oracle(n, d) == Upto(n, d, Full)

VARIABLES n, d, m, p, total, pc
vars == <<n, d, m, p, total, pc>>

\* m is the bound the loop reads: n, or n - 1 for the exclusive decoy
Init ==
    /\ n \in 0..MaxN
    /\ d \in 0..9
    /\ m = IF Mode = "exclusive" /\ n > 0 THEN n - 1 ELSE n
    /\ p = 1
    /\ total = 0
    /\ pc = "loop"

\* one digit position: full cycles of the higher digits, then the current digit
Step ==
    /\ pc = "loop"
    /\ IF p <= m
       THEN LET high == m \div (p * 10)
                cur == (m \div p) % 10
                low == m % p
                cycles == IF d > 0 \/ Mode = "leadingzero" THEN high * p
                          ELSE IF high > 0 THEN (high - 1) * p ELSE -1
            IN IF cycles < 0
               THEN /\ pc' = "done"
                    /\ UNCHANGED <<p, total>>
               ELSE /\ total' = total + cycles
                               + (IF cur > d THEN p ELSE IF cur = d THEN low + 1 ELSE 0)
                    /\ p' = p * 10
                    /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<p, total>>
    /\ UNCHANGED <<n, d, m>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ d \in 0..9
    /\ p \in {1, 10, 100, 1000, 10000}
    /\ total \in Nat
    /\ pc \in {"loop", "done"}

\* after the positions below p: total counts d at those positions over 1..n
Inv == pc = "loop" => total = Upto(n, d, p)

FinalCorrect == pc = "done" => total = Oracle(n, d)

Terminates == <>(pc = "done")
=============================================================================
