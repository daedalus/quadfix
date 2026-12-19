------------------------ MODULE PrimePartitionCount ------------------------
(***************************************************************************)
(* pp_coin_dp as a state machine: the primes <= n ascending as coins, each *)
(* pass ways[a] += ways[a - p] for a = p..n. Checked against the oracle    *)
(* (multisets of primes summing to n, by the largest part) for every       *)
(* n <= MaxN.                                                              *)
(* One = TRUE admits 1 as a coin (pp_one_decoy): TLC should report a       *)
(* violation of FinalCorrect.                                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, One

IsPrime(k) == k >= 2 /\ \A d \in 2..k - 1 : k % d # 0

\* the DP's coins ascending: the primes <= k (and 1 for the decoy)
RECURSIVE CoinsUpTo(_)
CoinsUpTo(k) ==
    IF k < 1 THEN <<>>
    ELSE IF IsPrime(k) \/ (One /\ k = 1) THEN Append(CoinsUpTo(k - 1), k) ELSE CoinsUpTo(k - 1)

\* the oracle: multisets of primes <= largest summing to rest
RECURSIVE Parts(_, _)
Parts(rest, largest) ==
    IF rest = 0 THEN 1
    ELSE LET Choices == {p \in 2..largest : IsPrime(p) /\ p <= rest}
             RECURSIVE Go(_)
             Go(S) == IF S = {} THEN 0 ELSE LET p == CHOOSE p \in S : TRUE IN Parts(rest - p, p) + Go(S \ {p})
         IN Go(Choices)

\* multisets over the first m DP coins summing to a (the DP's own count)
RECURSIVE Ways(_, _, _)
Ways(cs, m, a) ==
    IF m = 0 THEN IF a = 0 THEN 1 ELSE 0
    ELSE LET c == cs[m]
             RECURSIVE K(_)
             K(j) == IF j < 0 THEN 0 ELSE Ways(cs, m - 1, a - j * c) + K(j - 1)
         IN K(a \div c)

VARIABLES n, coins, i, a, ways, pc
vars == <<n, coins, i, a, ways, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ coins = CoinsUpTo(n)
    /\ i = 1
    /\ a = IF Len(CoinsUpTo(n)) = 0 THEN 0 ELSE CoinsUpTo(n)[1]
    /\ ways = [p \in 0..n |-> IF p = 0 THEN 1 ELSE 0]
    /\ pc = IF Len(CoinsUpTo(n)) = 0 THEN "done" ELSE "loop"

\* one cell; past n, the next coin's pass starts at that coin
Step ==
    /\ pc = "loop"
    /\ ways' = [ways EXCEPT ![a] = @ + ways[a - coins[i]]]
    /\ IF a = n
       THEN /\ i' = i + 1
            /\ a' = IF i < Len(coins) THEN coins[i + 1] ELSE 0
            /\ pc' = IF i < Len(coins) THEN "loop" ELSE "done"
       ELSE /\ a' = a + 1
            /\ UNCHANGED <<i, pc>>
    /\ UNCHANGED <<n, coins>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 1..Len(coins) + 1
    /\ \A p \in 0..n : ways[p] \in Nat
    /\ pc \in {"loop", "done"}

\* mid-pass: amounts below a use the first i coins, the rest the first i - 1
Inv ==
    \A p \in 0..n :
        ways[p] = IF pc = "loop" /\ p < a THEN Ways(coins, i, p) ELSE Ways(coins, i - 1, p)

FinalCorrect == pc = "done" => ways[n] = Parts(n, n)

Terminates == <>(pc = "done")
=============================================================================
