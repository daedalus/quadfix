--------------------------- MODULE EightDivisorCount ---------------------------
(***************************************************************************)
(* eight_divisor_count_lucy from library.toml as a state machine, checked  *)
(* against the divisor count (oracle_eight_divisor_count) for every N in   *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   if N < 24: return 0                                                   *)
(*   pi at every N // i by Lucy's sieve (as semiprime_count_lucy)          *)
(*   count = #{p : p^7 <= N}                                               *)
(*         + sum over p with 2 p^3 <= N of pi[N // p^3] - (p <= N // p^3)  *)
(*         + sum over p < q with p q^2 < N of pi[N // (p q)] - pi[q]       *)
(*                                                                         *)
(* One step per p of the sieve (the v run in descending order and each     *)
(* reads pi[v // p] below it, not yet updated for this p, so one           *)
(* simultaneous update is the same), then the three sums in one step.      *)
(* Same = 1 drops the (p <= N // p^3) term, which is                       *)
(* eight_divisor_count_fourth_power_decoy (without its N < 24 return).     *)
(* TLC should report a violation (EightDivisorCount_decoy.cfg): N = 16     *)
(* gives 1.                                                                *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Same

Isqrt(n) == CHOOSE r \in 0..n : r * r <= n /\ (r + 1) * (r + 1) > n

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

Pi(v) == Cardinality({q \in 2..v : IsPrime(q)})

Tau(k) == Cardinality({d \in 1..k : k % d = 0})

\* the oracle, computed once
Table == [N \in 0..MaxN |-> Cardinality({k \in 1..N : Tau(k) = 8})]

Values(n) == {n \div i : i \in 1..Isqrt(n)} \cup 1..(n \div Isqrt(n))

Survivors(v, p) == Cardinality({k \in 2..v : IsPrime(k) \/ \A e \in 2..(p - 1) : k % e # 0})

\* the decoy keeps its Lucy sieve down to N = 2; the impl returns 0 below 24
Start(N) == IF Same = 1 THEN N >= 2 ELSE N >= 24

VARIABLES N, r, pi, p, total, pc
vars == <<N, r, pi, p, total, pc>>

\* p^3 q: the primes q <= N // p^3, q = p excluded (the decoy keeps it)
Cube(q) == pi[N \div (q * q * q)] - (IF Same = 0 /\ q <= N \div (q * q * q) THEN 1 ELSE 0)

\* p q r: the primes r in (q, N // (p q)]
Pair(e) == pi[N \div (e[1] * e[2])] - pi[e[2]]

RECURSIVE SumCube(_), SumPair(_)
SumCube(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN Cube(x) + SumCube(S \ {x})
SumPair(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN Pair(x) + SumPair(S \ {x})

Init ==
    /\ N \in 0..MaxN
    /\ r = Isqrt(N)
    /\ pi = IF Start(N) THEN [v \in Values(N) |-> v - 1] ELSE [v \in {} |-> 0]
    /\ p = 2
    /\ total = 0
    /\ pc = IF Start(N) THEN "sieve" ELSE "done"

Sieve ==
    /\ pc = "sieve"
    /\ IF p <= r
       THEN /\ pi' = IF pi[p] > pi[p - 1]
                     THEN [v \in DOMAIN pi |-> IF v >= p * p THEN pi[v] - (pi[v \div p] - pi[p - 1])
                                               ELSE pi[v]]
                     ELSE pi
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE pc' = "count" /\ UNCHANGED <<pi, p>>
    /\ UNCHANGED <<N, r, total>>

Count ==
    /\ pc = "count"
    /\ LET primes == {q \in 2..r : pi[q] > pi[q - 1]}
       IN total' = Cardinality({q \in primes : q ^ 7 <= N})
                   + SumCube({q \in primes : 2 * q * q * q <= N})
                   + SumPair({e \in primes \X primes : e[1] < e[2] /\ e[1] * e[2] * e[2] < N})
    /\ pc' = "done"
    /\ UNCHANGED <<N, r, pi, p>>

Done == pc = "done" /\ UNCHANGED vars

Next == Sieve \/ Count \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Sieve \/ Count)

-----------------------------------------------------------------------------
TypeOK ==
    /\ N \in 0..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"sieve", "count", "done"}

\* Lucy's invariant: after the primes below p, pi[v] counts the survivors of 2..v
LucyPrefix == pc = "sieve" => \A v \in DOMAIN pi : pi[v] = Survivors(v, p)

\* after the sieve pi is the prime-counting function
PiExact == pc = "count" => \A v \in DOMAIN pi : pi[v] = Pi(v)

FinalCorrect == pc = "done" => total = Table[N]

Terminates == <>(pc = "done")
=============================================================================
