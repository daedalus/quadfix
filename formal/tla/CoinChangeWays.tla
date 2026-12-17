--------------------------- MODULE CoinChangeWays ---------------------------
(***************************************************************************)
(* coinways_dp as a state machine: coin by coin, amounts left to right,    *)
(* ways[a] += ways[a - c]. Checked against the multiset-count oracle for   *)
(* every coin list of length <= MaxCoins over CoinVals and every amount    *)
(* <= MaxAmount.                                                          *)
(* Assign = TRUE is a decoy that overwrites ways[a] instead of adding to   *)
(* it (the previous coins are lost); Seed = 0 drops ways[0] = 1. Either    *)
(* should make TLC report a violation of Inv.                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, Naturals

CONSTANTS MaxCoins, MaxAmount, CoinVals, Assign, Seed

Coins == UNION {[1..k -> CoinVals] : k \in 0..MaxCoins}

\* multisets from the first m coins summing to a
RECURSIVE Ways(_, _, _), KSum(_, _, _, _, _)
KSum(seq, m, a, c, k) ==
    IF k < 0 THEN 0
    ELSE (IF a - k * c >= 0 THEN Ways(seq, m - 1, a - k * c) ELSE 0) + KSum(seq, m, a, c, k - 1)
Ways(seq, m, a) ==
    IF m <= 0 THEN IF a = 0 THEN 1 ELSE 0
    ELSE KSum(seq, m, a, seq[m], a \div seq[m])

VARIABLES coins, amount, i, a, ways, pc
vars == <<coins, amount, i, a, ways, pc>>

Init ==
    /\ coins \in Coins
    /\ amount \in 0..MaxAmount
    /\ i = 1
    /\ a = 0
    /\ ways = [p \in 0..amount |-> IF p = 0 THEN Seed ELSE 0]
    /\ pc = "loop"

\* one cell: a < coin leaves it alone; otherwise add (or overwrite)
Step ==
    /\ pc = "loop"
    /\ i <= Len(coins)
    /\ a <= amount
    /\ LET c == coins[i]
       IN /\ ways' = [ways EXCEPT ![a] =
                          IF a < c THEN ways[a]
                          ELSE IF Assign THEN ways[a - c]
                          ELSE ways[a] + ways[a - c]]
          /\ a' = IF a = amount THEN 0 ELSE a + 1
          /\ i' = IF a = amount THEN i + 1 ELSE i
    /\ UNCHANGED <<coins, amount, pc>>

Done ==
    /\ pc = "loop"
    /\ i = Len(coins) + 1
    /\ pc' = "done"
    /\ UNCHANGED <<coins, amount, i, a, ways>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Done)

-----------------------------------------------------------------------------
TypeOK ==
    /\ coins \in Coins
    /\ amount \in 0..MaxAmount
    /\ i \in 1..Len(coins) + 1
    /\ a \in 0..amount
    /\ \A p \in 0..amount : ways[p] \in Nat
    /\ pc \in {"loop", "done"}

\* mid-pass: amounts below a use the first i coins, the rest use the first i-1
Inv ==
    \A p \in 0..amount :
        ways[p] = IF p < a /\ i <= Len(coins) THEN Ways(coins, i, p) ELSE Ways(coins, i - 1, p)

FinalCorrect ==
    pc = "done" => \A p \in 0..amount : ways[p] = Ways(coins, Len(coins), p)

Terminates == <>(pc = "done")
=============================================================================
