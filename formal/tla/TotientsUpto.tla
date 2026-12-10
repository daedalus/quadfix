----------------------------- MODULE TotientsUpto -----------------------------
(***************************************************************************)
(* totients_upto_sieve from library.toml as a state machine, checked       *)
(* against the gcd count (oracle_totients_upto) for every n in 0..MaxN.     *)
(*                                                                         *)
(*   phi = list(range(n + 1))                                              *)
(*   for p in range(2, n + 1):                                             *)
(*       if phi[p] == p:                                                   *)
(*           for m in range(p, n + 1, p): phi[m] -= phi[m] // p            *)
(*                                                                         *)
(* One step per p (its multiples updated at once). Powers = 1 repeats the  *)
(* update for every power p, p^2, ... dividing m, which is                 *)
(* totients_upto_per_power_decoy. TLC should report a violation            *)
(* (TotientsUpto_decoy.cfg): n = 4 gives phi(4) = 1.                       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Powers

Gcd(a, b) == CHOOSE d \in 1..b : a % d = 0 /\ b % d = 0 /\
                                 \A e \in 1..b : (a % e = 0 /\ b % e = 0) => e <= d

Oracle(n) == [k \in 0..n |-> Cardinality({j \in 1..k : Gcd(j, k) = 1})]

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* k times (1 - 1/q) over its prime factors q below p, in increasing q
RECURSIVE Partial(_, _)
Partial(k, p) == IF p <= 2 THEN k
                 ELSE LET x == Partial(k, p - 1)
                      IN IF IsPrime(p - 1) /\ k % (p - 1) = 0 THEN x - x \div (p - 1) ELSE x

\* the exponent of p in m (m >= 1)
RECURSIVE Val(_, _)
Val(m, p) == IF m % p # 0 THEN 0 ELSE 1 + Val(m \div p, p)

\* how many times the step for p updates m: once, or once per power of p dividing m
Times(m, p) == IF Powers = 1 THEN Val(m, p) ELSE 1

RECURSIVE Reduce(_, _, _)
Reduce(x, p, t) == IF t = 0 THEN x ELSE Reduce(x - x \div p, p, t - 1)

VARIABLES n, phi, p, pc
vars == <<n, phi, p, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ phi = [k \in 0..n |-> k]
    /\ p = 2
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= n
       THEN /\ phi' = IF phi[p] = p
                      THEN [m \in 0..n |-> IF m >= p /\ m % p = 0 THEN Reduce(phi[m], p, Times(m, p))
                                           ELSE phi[m]]
                      ELSE phi
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<phi, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ p \in 2..(MaxN + 2)
    /\ pc \in {"sieve", "done"}

\* the entry of p is untouched exactly when p is prime (or 0 or 1)
PrimeTest == pc = "sieve" /\ p <= n => (phi[p] = p <=> IsPrime(p))

\* after the primes below p every entry has their factors applied
SievePrefix == pc = "sieve" => \A k \in 0..n : phi[k] = Partial(k, p)

FinalCorrect == pc = "done" => phi = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
