------------------------------ MODULE MobiusUpto ------------------------------
(***************************************************************************)
(* mobius_upto_linear from library.toml as a state machine, checked        *)
(* against the defining sum of mu (oracle_mobius_upto) for every n in      *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   mu = [0] * (n + 1); mu[1] = 1                                         *)
(*   for i in range(2, n + 1):                                             *)
(*       if not composite[i]: primes.append(i); mu[i] = -1                 *)
(*       for p in primes:                                                  *)
(*           if i * p > n: break                                           *)
(*           composite[i * p] = 1                                          *)
(*           if i % p == 0: break                                          *)
(*           mu[i * p] = -mu[i]                                            *)
(*                                                                         *)
(* One step per i, then one per prime of the inner loop. Zero = 0 sets     *)
(* mu[i * p] = -mu[i] also when p divides i, which is                      *)
(* mobius_upto_no_square_decoy. TLC should report a violation              *)
(* (MobiusUpto_decoy.cfg): n = 4 gives mu(4) = 1.                          *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Zero

\* the defining sum: mu(1) = 1, and for k > 1 the mu(d) over the divisors of k sum to 0
RECURSIVE Mu(_), SumMu(_, _)
Mu(k) == IF k = 0 THEN 0 ELSE IF k = 1 THEN 1 ELSE -SumMu(k, k - 1)
SumMu(k, e) == IF e = 0 THEN 0 ELSE SumMu(k, e - 1) + (IF k % e = 0 THEN Mu(e) ELSE 0)

Table == [k \in 0..MaxN |-> Mu(k)]

Oracle(n) == [k \in 0..n |-> Table[k]]

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

VARIABLES n, mu, composite, primes, i, j, pc
vars == <<n, mu, composite, primes, i, j, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ mu = [k \in 0..n |-> IF k = 1 THEN 1 ELSE 0]
    /\ composite = {}
    /\ primes = <<>>
    /\ i = 2
    /\ j = 1
    /\ pc = "outer"

Outer ==
    /\ pc = "outer"
    /\ IF i <= n
       THEN /\ IF i \notin composite
               THEN primes' = Append(primes, i) /\ mu' = [mu EXCEPT ![i] = -1]
               ELSE UNCHANGED <<primes, mu>>
            /\ j' = 1
            /\ pc' = "inner"
       ELSE pc' = "done" /\ UNCHANGED <<primes, mu, j>>
    /\ UNCHANGED <<n, composite, i>>

Inner ==
    /\ pc = "inner"
    /\ IF j <= Len(primes) /\ i * primes[j] <= n
       THEN LET p == primes[j] IN
            /\ composite' = composite \cup {i * p}
            /\ IF i % p = 0
               THEN /\ mu' = [mu EXCEPT ![i * p] = IF Zero = 1 THEN 0 ELSE -mu[i]]
                    /\ i' = i + 1
                    /\ pc' = "outer"
                    /\ UNCHANGED j
               ELSE /\ mu' = [mu EXCEPT ![i * p] = -mu[i]]
                    /\ j' = j + 1
                    /\ UNCHANGED <<i, pc>>
       ELSE /\ i' = i + 1
            /\ pc' = "outer"
            /\ UNCHANGED <<composite, mu, j>>
    /\ UNCHANGED <<n, primes>>

Done == pc = "done" /\ UNCHANGED vars

Next == Outer \/ Inner \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Outer \/ Inner)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 2..(MaxN + 1)
    /\ composite \subseteq 4..MaxN
    /\ pc \in {"outer", "inner", "done"}

\* an unstruck i is prime when the outer loop reaches it
PrimeTest == pc = "outer" /\ i <= n => (i \notin composite <=> IsPrime(i))

\* the entries below i are final
FinalPrefix == pc = "outer" => \A k \in 0..(i - 1) : k <= n => mu[k] = Table[k]

FinalCorrect == pc = "done" => mu = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
