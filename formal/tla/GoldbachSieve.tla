----------------------------- MODULE GoldbachSieve -----------------------------
(***************************************************************************)
(* goldbach_sieve from library.toml (the n >= 4 int path) as a state       *)
(* machine, checked against the `goldbach_pairs` specification for every   *)
(* n in 4..MaxN.                                                           *)
(*                                                                         *)
(*   sieve = [1] * (n + 1); sieve[0] = sieve[1] = 0                        *)
(*   for p in range(2, isqrt(n) + 1):                                      *)
(*       if sieve[p]: sieve[p * p::p] = 0                                  *)
(*   return [(p, n - p) for p in range(2, n // 2 + 1)                      *)
(*           if sieve[p] and sieve[n - p]]                                 *)
(*                                                                         *)
(* The sieve is the set of numbers still marked prime. n < 4 returns []    *)
(* before the sieve (no pair of primes sums below 4).                      *)
(*                                                                         *)
(* Variant = "ok" is goldbach_sieve. Variant = "one" is                    *)
(* goldbach_one_decoy: 1 stays marked prime and p starts at 1              *)
(* (GoldbachSieve_decoy.cfg). The p < q decoy has no sieve change; it is   *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Variant

MinOf(S) == CHOOSE v \in S : \A w \in S : v <= w

RECURSIVE Asc(_)
Asc(S) == IF S = {} THEN <<>> ELSE LET m == MinOf(S) IN <<m>> \o Asc(S \ {m})

IsPrime(x) == x >= 2 /\ \A d \in 2..(x - 1) : x % d # 0

\* oracle_goldbach_pairs: p <= q, both prime, p + q = n, by p
OracleSeq(n) ==
    LET ps == Asc({ p \in 2..(n \div 2) : IsPrime(p) /\ IsPrime(n - p) })
    IN [t \in 1..Len(ps) |-> <<ps[t], n - ps[t]>>]

First == IF Variant = "one" THEN 1 ELSE 2

VARIABLES n, p, sieve, result, emitted
vars == <<n, p, sieve, result, emitted>>

Init ==
    /\ n \in 4..MaxN
    /\ p = 2
    /\ sieve = First..n
    /\ result = <<>>
    /\ emitted = FALSE

\* p is a candidate factor while p * p <= n
Cross ==
    /\ p * p <= n
    /\ sieve' = IF p \in sieve THEN sieve \ { x \in (p * p)..n : x % p = 0 } ELSE sieve
    /\ p' = p + 1
    /\ UNCHANGED <<n, result, emitted>>

Emit ==
    /\ p * p > n /\ ~emitted
    /\ LET ps == Asc({ q \in First..(n \div 2) : q \in sieve /\ (n - q) \in sieve })
       IN result' = [t \in 1..Len(ps) |-> <<ps[t], n - ps[t]>>]
    /\ emitted' = TRUE
    /\ UNCHANGED <<n, p, sieve>>

Done == emitted /\ UNCHANGED vars

Next == Cross \/ Emit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Cross \/ Emit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 4..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ emitted \in BOOLEAN

\* a prime is never crossed out
PrimesStay == \A x \in 2..n : IsPrime(x) => x \in sieve

\* a composite with a prime factor q < p, q * q <= x, is already crossed out
CompositesGo ==
    \A x \in 2..n :
        (\E q \in 2..(p - 1) : IsPrime(q) /\ q * q <= x /\ x % q = 0) => x \notin sieve

\* once p * p > n every composite up to n has been crossed out
SieveDone == p * p > n => \A x \in 2..n : (x \in sieve) = IsPrime(x)

FinalCorrect == emitted => result = OracleSeq(n)

Terminates == <>emitted
=============================================================================
