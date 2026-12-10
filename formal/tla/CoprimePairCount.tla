-------------------------- MODULE CoprimePairCount --------------------------
(***************************************************************************)
(* coprime_pair_count_totient from library.toml as a state machine,        *)
(* checked against the pairs 1 <= i < j <= n with gcd(i, j) = 1            *)
(* (oracle_coprime_pair_count) for every n in 0..MaxN.                     *)
(*                                                                         *)
(*   phi = [0, 1, ..., n]                                                  *)
(*   for p in 2..n: if phi[p] == p:                                        *)
(*       for m in multiples of p: phi[m] -= phi[m] // p                    *)
(*   return sum(phi[2:])                                                   *)
(*                                                                         *)
(* One step per p (its multiples at once), one per summed entry. From = 1  *)
(* starts the sum at phi[1], which is coprime_pair_count_with_one_decoy.   *)
(* TLC should report a violation (CoprimePairCount_decoy.cfg): n = 1      *)
(* gives 1.                                                                *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, From

Coprime(i, j) == \A e \in 2..j : ~(i % e = 0 /\ j % e = 0)

\* the coprime i < j for one j
Below(j) == Cardinality({i \in 1..(j - 1) : Coprime(i, j)})

\* the pairs 1 <= i < j <= N with gcd 1
RECURSIVE Oracle(_)
Oracle(N) == IF N < 2 THEN 0 ELSE Below(N) + Oracle(N - 1)

\* k times (1 - 1/q) over the primes q < p dividing k
Partial(k, p) == LET qs == {q \in 2..(p - 1) : k % q = 0 /\ \A e \in 2..(q - 1) : q % e # 0}
                     RECURSIVE Apply(_, _)
                     Apply(v, S) == IF S = {} THEN v
                                    ELSE LET q == CHOOSE x \in S : TRUE
                                         IN Apply(v - v \div q, S \ {q})
                 IN Apply(k, qs)

VARIABLES n, phi, p, k, total, pc
vars == <<n, phi, p, k, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ phi = [i \in 0..MaxN |-> i]
    /\ p = 2
    /\ k = From
    /\ total = 0
    /\ pc = IF n < From THEN "done" ELSE "sieve"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= n
       THEN /\ phi' = IF phi[p] = p
                      THEN [i \in 0..MaxN |-> IF i <= n /\ i % p = 0 THEN phi[i] - phi[i] \div p ELSE phi[i]]
                      ELSE phi
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "sum"
            /\ UNCHANGED <<phi, p>>
    /\ UNCHANGED <<n, k, total>>

Sum ==
    /\ pc = "sum"
    /\ IF k <= n
       THEN /\ total' = total + phi[k]
            /\ k' = k + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<total, k>>
    /\ UNCHANGED <<n, phi, p>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Sum \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Sum)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ phi \in [0..MaxN -> Nat]
    /\ p \in 2..(MaxN + 1)
    /\ k \in 1..(MaxN + 1)
    /\ pc \in {"sieve", "sum", "done"}

\* each entry is k times (1 - 1/q) over the primes q sieved so far that divide it
SieveInv == pc = "sieve" => \A i \in 1..n : phi[i] = Partial(i, p)

\* the running sum = the coprime pairs whose larger item is below k
Running == pc = "sum" => total = Oracle(k - 1)

FinalCorrect == pc = "done" => total = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
