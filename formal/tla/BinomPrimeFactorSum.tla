------------------------ MODULE BinomPrimeFactorSum ------------------------
(***************************************************************************)
(* binom_prime_factor_sum_legendre from library.toml as a state machine,    *)
(* checked against the factoring of C(n, r) (oracle_binom_prime_factor_sum) *)
(* for every 0 <= r <= n <= MaxN. The size cutoff only selects the          *)
(* factoring itself, so the model takes every (n, r).                       *)
(*                                                                         *)
(*   for p in primes <= n:                                                 *)
(*       exponent = e(n) - e(r) - e(n - r),  e(m) = m//p + m//p^2 + ...     *)
(*       total += p * exponent                                             *)
(*                                                                         *)
(* One step per candidate p. Distinct = 1 adds p once when the exponent is  *)
(* positive, which is binom_prime_factor_sum_distinct_decoy. TLC should     *)
(* report a violation (BinomPrimeFactorSum_decoy.cfg): (4, 1) gives 2.      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Distinct

IsPrime(q) == q >= 2 /\ \A d \in 2..(q - 1) : q % d # 0

RECURSIVE Fact(_)
Fact(m) == IF m <= 1 THEN 1 ELSE m * Fact(m - 1)
Binom(n, r) == Fact(n) \div (Fact(r) * Fact(n - r))

\* e(m) = m // p + m // p^2 + ... (Legendre)
RECURSIVE Leg(_, _)
Leg(m, p) == IF m < p THEN 0 ELSE m \div p + Leg(m \div p, p)

\* the exponent of p in c, by division
RECURSIVE Val(_, _)
Val(c, p) == IF c % p = 0 THEN 1 + Val(c \div p, p) ELSE 0

\* oracle: sum of the prime factors of C(n, r), with multiplicity, below a bound
RECURSIVE Sopfr(_, _)
Sopfr(c, p) == IF p < 2 THEN 0
               ELSE Sopfr(c, p - 1) + (IF IsPrime(p) THEN p * Val(c, p) ELSE 0)

VARIABLES n, r, p, total
vars == <<n, r, p, total>>

Init ==
    /\ n \in 0..MaxN
    /\ r \in 0..n
    /\ p = 2
    /\ total = 0

Step ==
    /\ p <= n
    /\ IF IsPrime(p)
       THEN LET e == Leg(n, p) - Leg(r, p) - Leg(n - r, p) IN
            total' = total + (IF Distinct = 1 THEN (IF e > 0 THEN p ELSE 0) ELSE p * e)
       ELSE UNCHANGED total
    /\ p' = p + 1
    /\ UNCHANGED <<n, r>>

Done == p > n /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ r \in 0..n
    /\ p \in 2..(MaxN + 2)
    /\ total >= 0

\* Legendre: the exponent of each prime q in C(n, r) is e(n) - e(r) - e(n - r)
LegendreExact == \A q \in 2..n : IsPrime(q) =>
                    Val(Binom(n, r), q) = Leg(n, q) - Leg(r, q) - Leg(n - r, q)

\* the total holds the prime factors below p, with multiplicity
PrefixExact == Distinct = 0 => total = Sopfr(Binom(n, r), p - 1)

FinalCorrect == p > n => total = Sopfr(Binom(n, r), n)

Terminates == <>(p > n)
=============================================================================
