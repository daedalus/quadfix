---------------------------- MODULE SemiprimeCount ----------------------------
(***************************************************************************)
(* semiprime_count_lucy from library.toml as a state machine, checked      *)
(* against the prime-pair count (oracle_semiprime_count) for every n in    *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   if n < 4: return 0                                                    *)
(*   r = isqrt(n); values = every n // i, descending; pi[v] = v - 1        *)
(*   for p in range(2, r + 1):                                             *)
(*       if pi[p] > pi[p - 1]:                                             *)
(*           for v in values while v >= p * p:                             *)
(*               pi[v] -= pi[v // p] - pi[p - 1]                           *)
(*   return sum(pi[n // p] - pi[p] + 1 for primes p <= r)                  *)
(*                                                                         *)
(* One step per p: the v run in descending order and each reads pi[v // p] *)
(* below it, not yet updated for this p, so one simultaneous update is the *)
(* same. Then one step per p of the sum. Square = 0 drops the + 1, which   *)
(* is semiprime_count_no_square_decoy. TLC should report a violation       *)
(* (SemiprimeCount_decoy.cfg): n = 4 gives 0.                              *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Square

Isqrt(n) == CHOOSE r \in 0..n : r * r <= n /\ (r + 1) * (r + 1) > n

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

Pi(v) == Cardinality({q \in 2..v : IsPrime(q)})

Oracle(n) == Cardinality({<<a, b>> \in (2..n) \X (2..n) : a <= b /\ a * b <= n /\
                                                       IsPrime(a) /\ IsPrime(b)})

Values(n) == {n \div i : i \in 1..Isqrt(n)} \cup 1..(n \div Isqrt(n))

\* the k in 2..v that are prime or have no prime factor below p
Survivors(v, p) == Cardinality({k \in 2..v : IsPrime(k) \/ \A e \in 2..(p - 1) : k % e # 0})

VARIABLES n, r, pi, p, total, pc
vars == <<n, r, pi, p, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ r = Isqrt(n)
    /\ pi = IF n < 4 THEN [v \in {} |-> 0] ELSE [v \in Values(n) |-> v - 1]
    /\ p = 2
    /\ total = 0
    /\ pc = IF n < 4 THEN "done" ELSE "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= r
       THEN /\ pi' = IF pi[p] > pi[p - 1]
                     THEN [v \in DOMAIN pi |-> IF v >= p * p THEN pi[v] - (pi[v \div p] - pi[p - 1])
                                               ELSE pi[v]]
                     ELSE pi
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "sum" /\ p' = 2 /\ UNCHANGED pi
    /\ UNCHANGED <<n, r, total>>

Sum ==
    /\ pc = "sum"
    /\ IF p <= r
       THEN /\ total' = IF pi[p] > pi[p - 1]
                        THEN total + pi[n \div p] - pi[p] + Square
                        ELSE total
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<total, p>>
    /\ UNCHANGED <<n, r, pi>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Sum \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Sum)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"sieve", "sum", "done"}

\* Lucy's invariant: after the primes below p, pi[v] counts the survivors of 2..v
LucyPrefix == pc = "sieve" => \A v \in DOMAIN pi : pi[v] = Survivors(v, p)

\* after the sieve pi is the prime-counting function
PiExact == pc = "sum" => \A v \in DOMAIN pi : pi[v] = Pi(v)

FinalCorrect == pc = "done" => total = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
