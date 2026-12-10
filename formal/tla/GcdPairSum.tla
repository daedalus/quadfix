----------------------------- MODULE GcdPairSum -----------------------------
(***************************************************************************)
(* gcd_pair_sum_totient from library.toml as a state machine, checked      *)
(* against gcd(i, j) summed over 1 <= i <= j <= N (oracle_gcd_pair_sum)    *)
(* for every N in 0..MaxN.                                                 *)
(*                                                                         *)
(*   phi = [0, 1, ..., N]                                                  *)
(*   for p in 2..N: if phi[p] == p:                                        *)
(*       for m in multiples of p: phi[m] -= phi[m] // p                    *)
(*   for k in 2..N: phi[k] += phi[k - 1]          (prefix sums, Phi)       *)
(*   total = sum of d * phi[N // d] for d in 1..N                          *)
(*                                                                         *)
(* One step per p, per k and per d. Diag = 0 zeroes phi[1] before the      *)
(* prefix sums, which is gcd_pair_sum_off_diagonal_decoy. TLC should       *)
(* report a violation (GcdPairSum_decoy.cfg): N = 1 gives 0.               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Diag

Gcd(a, b) == CHOOSE g \in 1..a : a % g = 0 /\ b % g = 0
                                 /\ \A e \in (g + 1)..a : ~(a % e = 0 /\ b % e = 0)

Phi1(m) == Cardinality({i \in 1..m : Gcd(i, m) = 1})

\* the totient prefix sum Phi(m) = phi(1) + ... + phi(m)
RECURSIVE PhiSum(_)
PhiSum(m) == IF m < 1 THEN 0 ELSE Phi1(m) + PhiSum(m - 1)

\* gcd(i, j) for i in 1..i0, j fixed
RECURSIVE Column(_, _)
Column(i0, j) == IF i0 < 1 THEN 0 ELSE Gcd(i0, j) + Column(i0 - 1, j)

\* sum of gcd(i, j) over 1 <= i <= j <= N
RECURSIVE Oracle(_)
Oracle(N) == IF N < 1 THEN 0 ELSE Column(N, N) + Oracle(N - 1)

\* the pairs i <= j <= N with gcd exactly g, weighted by g, for g in 1..G
RECURSIVE Weighted(_, _)
Weighted(N, G) == IF G < 1 THEN 0 ELSE G * PhiSum(N \div G) + Weighted(N, G - 1)

VARIABLES n, phi, p, k, d, total, pc
vars == <<n, phi, p, k, d, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ phi = [i \in 0..MaxN |-> i]
    /\ p = 2
    /\ k = 2
    /\ d = 1
    /\ total = 0
    /\ pc = IF n < 1 THEN "done" ELSE "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= n
       THEN /\ phi' = IF phi[p] = p
                      THEN [i \in 0..MaxN |-> IF i <= n /\ i % p = 0 THEN phi[i] - phi[i] \div p ELSE phi[i]]
                      ELSE phi
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE /\ phi' = IF Diag = 0 THEN [phi EXCEPT ![1] = 0] ELSE phi
            /\ pc' = "prefix"
            /\ UNCHANGED p
    /\ UNCHANGED <<n, k, d, total>>

Prefix ==
    /\ pc = "prefix"
    /\ IF k <= n
       THEN /\ phi' = [phi EXCEPT ![k] = phi[k] + phi[k - 1]]
            /\ k' = k + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "sum"
            /\ UNCHANGED <<phi, k>>
    /\ UNCHANGED <<n, p, d, total>>

Sum ==
    /\ pc = "sum"
    /\ IF d <= n
       THEN /\ total' = total + d * phi[n \div d]
            /\ d' = d + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<total, d>>
    /\ UNCHANGED <<n, phi, p, k>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Prefix \/ Sum \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Prefix \/ Sum)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ phi \in [0..MaxN -> Nat]
    /\ p \in 2..(MaxN + 1)
    /\ k \in 2..(MaxN + 1)
    /\ d \in 1..(MaxN + 1)
    /\ pc \in {"sieve", "prefix", "sum", "done"}

\* once sieved, the table holds phi; while summing prefixes, Phi below k and phi from k
Table == /\ pc = "prefix" => \A i \in 1..n : phi[i] = IF i < k THEN PhiSum(i) ELSE Phi1(i)
         /\ pc = "sum" => \A i \in 1..n : phi[i] = PhiSum(i)

\* the running total = the pairs with gcd below d, each weighted by its gcd
Running == pc = "sum" => total = Weighted(n, d - 1)

FinalCorrect == pc = "done" => total = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
