----------------------------- MODULE RadicalsUpto -----------------------------
(***************************************************************************)
(* radicals_upto_sieve from library.toml as a state machine, checked       *)
(* against the product of the prime divisors (oracle_radicals_upto) for    *)
(* every n in 0..MaxN.                                                     *)
(*                                                                         *)
(*   rad = [1] * (n + 1); rad[0] = 0                                       *)
(*   for p in range(2, n + 1):                                             *)
(*       if rad[p] == 1:                                                   *)
(*           for m in range(p, n + 1, p): rad[m] *= p                      *)
(*                                                                         *)
(* One step per p (its multiples updated at once). Powers = 1 multiplies   *)
(* p in once per power p, p^2, ... dividing m, which is                    *)
(* radicals_upto_per_power_decoy. TLC should report a violation            *)
(* (RadicalsUpto_decoy.cfg): n = 4 gives rad(4) = 4.                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, Powers

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* the product of the prime factors of k below e
RECURSIVE Below(_, _)
Below(k, e) == IF e <= 2 THEN 1
               ELSE Below(k, e - 1) * (IF IsPrime(e - 1) /\ k % (e - 1) = 0 THEN e - 1 ELSE 1)

Oracle(n) == [k \in 0..n |-> IF k = 0 THEN 0 ELSE Below(k, k + 1)]

\* the exponent of p in m (m >= 1)
RECURSIVE Val(_, _)
Val(m, p) == IF m % p # 0 THEN 0 ELSE 1 + Val(m \div p, p)

Factor(m, p) == IF Powers = 1 THEN p ^ Val(m, p) ELSE p

VARIABLES n, rad, p, pc
vars == <<n, rad, p, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ rad = [k \in 0..n |-> IF k = 0 THEN 0 ELSE 1]
    /\ p = 2
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= n
       THEN /\ rad' = IF rad[p] = 1
                      THEN [m \in 0..n |-> IF m >= p /\ m % p = 0 THEN rad[m] * Factor(m, p)
                                           ELSE rad[m]]
                      ELSE rad
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<rad, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ p \in 2..(MaxN + 2)
    /\ pc \in {"sieve", "done"}

\* an entry still 1 at p is prime
PrimeTest == pc = "sieve" /\ p <= n => (rad[p] = 1 <=> IsPrime(p))

\* after the primes below p every entry is their product over its prime factors
SievePrefix == pc = "sieve" => \A k \in 1..n : rad[k] = Below(k, p)

FinalCorrect == pc = "done" => rad = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
