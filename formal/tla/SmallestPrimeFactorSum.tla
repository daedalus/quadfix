------------------------ MODULE SmallestPrimeFactorSum ------------------------
(***************************************************************************)
(* smallest_prime_factor_sum_sieve from library.toml as a state machine,   *)
(* checked against the smallest prime factors of 2..n summed               *)
(* (oracle_smallest_prime_factor_sum) for every n in 0..MaxN.              *)
(*                                                                         *)
(*   flags = all set; total = 0; p = 2                                     *)
(*   while p * p <= n:                                                     *)
(*       if flags[p]:                                                      *)
(*           for m in range(p * p, n + 1, p):                              *)
(*               if flags[m]: flags[m] = 0; total += p                     *)
(*       p += 1                                                            *)
(*   for k in range(2, n + 1): if flags[k]: total += k                     *)
(*                                                                         *)
(* One step per p (its multiples struck at once), one for the survivors.   *)
(* One = 1 starts the survivors at 1, which is                             *)
(* smallest_prime_factor_sum_with_one_decoy. TLC should report a violation *)
(* (SmallestPrimeFactorSum_decoy.cfg): n = 1 gives 1.                      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, One

Least(k) == CHOOSE d \in 2..k : k % d = 0 /\ \A e \in 2..(d - 1) : k % e # 0

\* F(k) summed over a set of distinct k
RECURSIVE SumOf(_, _)
SumOf(S, isLeast) == IF S = {} THEN 0
                     ELSE LET x == CHOOSE y \in S : TRUE
                          IN (IF isLeast THEN Least(x) ELSE x) + SumOf(S \ {x}, isLeast)

Oracle(n) == SumOf(2..n, TRUE)

VARIABLES n, struck, total, p, pc
vars == <<n, struck, total, p, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ struck = {}
    /\ total = 0
    /\ p = 2
    /\ pc = "sieve"

\* the multiples of p from p * p not struck yet
Fresh(q) == {m \in (q * q)..n : m % q = 0 /\ m \notin struck}

Sieve ==
    /\ pc = "sieve"
    /\ IF p * p <= n
       THEN /\ IF p \notin struck
               THEN struck' = struck \cup Fresh(p) /\ total' = total + p * Cardinality(Fresh(p))
               ELSE UNCHANGED <<struck, total>>
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE /\ total' = total + SumOf({k \in (IF One = 1 THEN 1 ELSE 2)..n : k \notin struck}, FALSE)
            /\ pc' = "done"
            /\ UNCHANGED <<struck, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ struck \subseteq 4..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"sieve", "done"}

\* the total so far is the smallest factors of the struck numbers, which are all below p
StruckTotal == pc = "sieve" => /\ \A k \in struck : Least(k) < p
                               /\ total = SumOf(struck, TRUE)

\* an unstruck number has no prime factor below p (besides itself)
Unstruck == pc = "sieve" => \A k \in (2..n) \ struck : \A e \in 2..(p - 1) : e < k => k % e # 0

FinalCorrect == pc = "done" => total = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
