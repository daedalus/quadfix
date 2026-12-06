----------------------------- MODULE CoprimeSieve -----------------------------
(***************************************************************************)
(* coprime_sieve from library.toml (the n >= 128 path) as a state machine, *)
(* checked against the `coprime_pairs` specification for every n <= MaxN.  *)
(*                                                                         *)
(*   for i in range(1, n + 1):                                             *)
(*       ok = [1] * (n - i)                       # j = i + 1 .. n        *)
(*       for each prime p dividing i: cross out the multiples of p in ok   *)
(*       result += [(i, j) for j in compress(range(i + 1, n + 1), ok)]     *)
(*                                                                         *)
(* One i per step. The smallest-prime-factor table that finds the primes   *)
(* of i is abstracted as the set of primes dividing i.                     *)
(*                                                                         *)
(* Lo = 1 is coprime_sieve. Lo = 0 is coprime_self_decoy: j starts at i,   *)
(* so (1, 1) is a pair (CoprimeSieve_decoy.cfg). The j-outer decoy has no  *)
(* sieve; it is checked in Python.                                         *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Lo

MinOf(S) == CHOOSE v \in S : \A w \in S : v <= w

RECURSIVE Asc(_)
Asc(S) == IF S = {} THEN <<>> ELSE LET m == MinOf(S) IN <<m>> \o Asc(S \ {m})

IsPrime(x) == x >= 2 /\ \A d \in 2..(x - 1) : x % d # 0
PrimesOf(x) == { p \in 2..x : IsPrime(p) /\ x % p = 0 }

\* oracle_coprime_pairs: i and j share no divisor above 1
Coprime(x, y, m) == \A d \in 2..m : ~(x % d = 0 /\ y % d = 0)

VARIABLES n, i, result
vars == <<n, i, result>>

\* the j that survive the crossing out for this i
Kept(x, m) ==
    LET crossed == UNION { { j \in (x + Lo)..m : j % p = 0 } : p \in PrimesOf(x) }
    IN ((x + Lo)..m) \ crossed

RECURSIVE OracleUpTo(_, _)
OracleUpTo(m, nn) ==
    IF m = 0 THEN <<>>
    ELSE LET row == Asc({ j \in (m + 1)..nn : Coprime(m, j, nn) })
         IN OracleUpTo(m - 1, nn) \o [t \in 1..Len(row) |-> <<m, row[t]>>]

Init ==
    /\ n \in 0..MaxN
    /\ i = 1
    /\ result = <<>>

Step ==
    /\ i <= n
    /\ LET row == Asc(Kept(i, n))
       IN result' = result \o [t \in 1..Len(row) |-> <<i, row[t]>>]
    /\ i' = i + 1
    /\ UNCHANGED n

Done == i > n /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 1..(MaxN + 1)

\* crossing out the multiples of the primes of i keeps exactly the coprime j
KeptIsCoprime == i <= n => Kept(i, n) = { j \in (i + 1)..n : Coprime(i, j, n) }

\* the pairs so far are the oracle's pairs for i' < i, in order
ResultIsOracle == result = OracleUpTo(i - 1, n)

FinalCorrect == i > n => result = OracleUpTo(n, n)

Terminates == <>(i > n)
=============================================================================
