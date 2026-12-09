------------------------------ MODULE MinCoins ------------------------------
(***************************************************************************)
(* min_coins_dp from library.toml as a state machine, checked against the  *)
(* `min_coins` specification (oracle_min_coins) for every amount <= MaxN.  *)
(*                                                                         *)
(*   dp = [0] + [INF] * upto                                               *)
(*   for a in 1..upto: dp[a] = 1 + min dp[a - c] over coins c <= a         *)
(*                                                                         *)
(* dp[a + 1] holds the best count for amount a; INF = MaxN + 1 marks the   *)
(* unreachable amounts. `upto` is the amount the run stops at.             *)
(*                                                                         *)
(* BadGreedy = TRUE is min_coins_greedy_decoy (largest-first): the final    *)
(* amount is costed greedily instead of from the table. With               *)
(* Coins = <<4, 3, 1>> and upto = 6 greedy gives 3, the table 2.           *)
(* TLC should report a violation (MinCoins_decoy.cfg).                     *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, BadGreedy, C1, C2, C3

Coins == <<C1, C2, C3>>

INF == MaxN + 1
CoinsSet == {Coins[i] : i \in 1..Len(Coins)}
Usable(bb) == {c \in CoinsSet : c <= bb}
MinOf(S) == CHOOSE x \in S : \A y \in S : x <= y

\* oracle_min_coins: fewest coins summing to a, INF when impossible
RECURSIVE MC(_)
MC(a) ==
    IF a = 0 THEN 0
    ELSE IF a < 0 THEN INF
    ELSE LET vs == {MC(a - c) + 1 : c \in CoinsSet}
         IN IF vs = {} THEN INF
            ELSE LET m == MinOf(vs) IN IF m > MaxN THEN INF ELSE m

\* min_coins_greedy_decoy on descending Coins: take as many as fit, largest first.
\* A nonzero remainder at the end is reported as MaxN + 999 (not a coin count).
RECURSIVE Greedy(_, _)
Greedy(rem, idx) ==
    IF idx > Len(Coins)
    THEN IF rem = 0 THEN 0 ELSE MaxN + 999
    ELSE LET c == Coins[idx]
             take == rem \div c
         IN take + Greedy(rem - take * c, idx + 1)

VARIABLES upto, i, dp, pc
vars == <<upto, i, dp, pc>>

Init ==
    /\ upto \in 0..MaxN
    /\ i = 0
    /\ dp = [a \in 1..MaxN + 1 |-> IF a = 1 THEN 0 ELSE INF]
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < upto
       THEN LET b == i + 1
                cand == {dp[b - c + 1] + 1 : c \in Usable(b)}
                \* unreachable entries contribute INF + 1; clamp them back to INF
                best == IF cand = {} THEN INF
                        ELSE LET m == MinOf(cand) IN IF m > INF THEN INF ELSE m
            IN /\ dp' = [dp EXCEPT ![b + 1] = best]
               /\ i' = b
               /\ UNCHANGED <<upto, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<i, upto, dp>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ upto \in 0..MaxN
    /\ i \in 0..MaxN
    /\ dp \in [1..MaxN + 1 -> 0..MaxN + 1]
    /\ pc \in {"run", "done"}

\* Every filled entry is the oracle value for its amount.
TableCorrect == \A a \in 0..i : dp[a + 1] = MC(a)

\* Same amounts as the oracle; under BadGreedy the final amount is greedy's.
FinalCorrect ==
    pc = "done" =>
        IF BadGreedy
        THEN Greedy(upto, 1) = MC(upto)
        ELSE \A a \in 0..upto : dp[a + 1] = MC(a)

\* The counter never passes the stopping amount.
Bounded == i <= upto

Terminates == <>(pc = "done")
=============================================================================
