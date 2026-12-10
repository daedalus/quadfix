---------------------------- MODULE SquarefreeCount ----------------------------
(***************************************************************************)
(* squarefree_count_mobius from library.toml as a state machine, checked   *)
(* against the squarefree count (oracle_squarefree_count) for every n in   *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   s = isqrt(n); mu = [1] * (s + 1)                                      *)
(*   for p in range(2, s + 1):                                             *)
(*       if not composite[p]:                                              *)
(*           for m in multiples of p: composite[m] = 1; mu[m] = -mu[m]     *)
(*           for m in multiples of p * p: mu[m] = 0                        *)
(*   return sum(mu[d] * (n // (d * d)) for d in range(1, s + 1))           *)
(*                                                                         *)
(* One step per p (its multiples updated at once), then one per d. Below = *)
(* 1 sums (n - 1) // d^2, which is squarefree_count_below_decoy. TLC       *)
(* should report a violation (SquarefreeCount_decoy.cfg): n = 1 gives 0.   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Below

Isqrt(n) == CHOOSE r \in 0..n : r * r <= n /\ (r + 1) * (r + 1) > n

Squarefree(k) == \A q \in 2..k : k % (q * q) # 0

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* mu from its factor-parity definition
MuDef(k) == IF ~Squarefree(k) THEN 0
            ELSE IF Cardinality({q \in 2..k : IsPrime(q) /\ k % q = 0}) % 2 = 0 THEN 1 ELSE -1

Oracle(n) == Cardinality({k \in 1..n : Squarefree(k)})

Top(n) == IF Below = 1 THEN n - 1 ELSE n

VARIABLES n, s, mu, composite, p, d, total, pc
vars == <<n, s, mu, composite, p, d, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ s = Isqrt(n)
    /\ mu = [k \in 0..s |-> 1]
    /\ composite = {}
    /\ p = 2
    /\ d = 1
    /\ total = 0
    /\ pc = "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= s
       THEN /\ IF p \notin composite
               THEN /\ composite' = composite \cup {m \in p..s : m % p = 0}
                    /\ mu' = [m \in 0..s |-> IF m >= p /\ m % (p * p) = 0 THEN 0
                                             ELSE IF m >= p /\ m % p = 0 THEN -mu[m]
                                             ELSE mu[m]]
               ELSE UNCHANGED <<composite, mu>>
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "sum" /\ UNCHANGED <<composite, mu, p>>
    /\ UNCHANGED <<n, s, d, total>>

Sum ==
    /\ pc = "sum"
    /\ IF d <= s
       THEN /\ total' = total + mu[d] * (Top(n) \div (d * d))
            /\ d' = d + 1
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<total, d>>
    /\ UNCHANGED <<n, s, mu, composite, p>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Sum \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Sum)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ s \in 0..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ d \in 1..(MaxN + 1)
    /\ pc \in {"sieve", "sum", "done"}

\* after the sieve mu agrees with its definition on 1..s
MuExact == pc # "sieve" => \A k \in 1..s : mu[k] = MuDef(k)

FinalCorrect == pc = "done" => total = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
