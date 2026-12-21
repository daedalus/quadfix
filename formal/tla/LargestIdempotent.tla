-------------------------- MODULE LargestIdempotent --------------------------
(***************************************************************************)
(* idem_crt past its cutover as a state machine: scan d from isqrt(n) for  *)
(* isqrt(n) div 3 + 1 steps (a = n - d is idempotent iff n | d(d + 1)),    *)
(* then strip 2 and 3, one transition per trial divisor p = 5, 7, 11, ...  *)
(* (steps 2, 4), the leftover prime, and one CRT transition per prime      *)
(* power q: the idempotents double with e_q == 1 (mod q), 0 (mod n / q).   *)
(* Checked against the oracle (the largest a < n with a^2 == a) for every  *)
(* n in 1..MaxN. The 2048 cutover and the non-int scan are not modelled.   *)
(* Mode = "trivial" is idem_trivial_decoy (a = 1 ignored), "noinverse"     *)
(* idem_noinverse_decoy (e_q = n / q); both skip the scan, as the decoys   *)
(* do: TLC should report a violation of FinalCorrect.                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, Mode

Max(S) == CHOOSE x \in S : \A y \in S : y <= x
Isqrt(k) == CHOOSE r \in 0..k : r * r <= k /\ (r + 1) * (r + 1) > k
M(k) == Max({a \in 0..(k - 1) : (a * a - a) % k = 0})
Inv(c, q) == CHOOSE x \in 1..q : (c * x) % q = 1

\* the power of q in m: Pow(12, 2) = 4
RECURSIVE Pow(_, _)
Pow(m, q) == IF m % q = 0 THEN q * Pow(m \div q, q) ELSE 1

RECURSIVE Prod(_)
Prod(s) == IF s = <<>> THEN 1 ELSE Head(s) * Prod(Tail(s))

Idempotent(s, k) == (s * s - s) % k = 0

VARIABLES n, d, m, p, step, powers, i, sums, result, pc
vars == <<n, d, m, p, step, powers, i, sums, result, pc>>

Init ==
    /\ n \in 1..MaxN
    /\ d = Isqrt(n)
    /\ m = n
    /\ p = 5
    /\ step = 2
    /\ powers = <<>>
    /\ i = 1
    /\ sums = {0}
    /\ result = 0
    /\ pc = IF Mode = "crt" THEN "scan" ELSE "small"

\* one budget step: n | d(d + 1) returns n - d
Scan ==
    /\ pc = "scan"
    /\ IF d < Isqrt(n) + Isqrt(n) \div 3 + 1
       THEN IF (d * (d + 1)) % n = 0
            THEN /\ result' = n - d
                 /\ pc' = "done"
                 /\ UNCHANGED d
            ELSE /\ d' = d + 1
                 /\ UNCHANGED <<result, pc>>
       ELSE /\ pc' = "small"
            /\ UNCHANGED <<d, result>>
    /\ UNCHANGED <<n, m, p, step, powers, i, sums>>

\* 2 and 3 first, as the wheel skips their multiples
Small ==
    /\ pc = "small"
    /\ powers' = SelectSeq(<<Pow(m, 2), Pow(m, 3)>>, LAMBDA q : q > 1)
    /\ m' = m \div (Pow(m, 2) * Pow(m, 3))
    /\ pc' = "trial"
    /\ UNCHANGED <<n, d, p, step, i, sums, result>>

\* one trial divisor 6k +- 1, then the leftover prime
Trial ==
    /\ pc = "trial"
    /\ IF p * p <= m
       THEN /\ IF m % p = 0
               THEN /\ powers' = Append(powers, Pow(m, p))
                    /\ m' = m \div Pow(m, p)
               ELSE UNCHANGED <<powers, m>>
            /\ p' = p + step
            /\ step' = 6 - step
            /\ UNCHANGED pc
       ELSE /\ powers' = IF m > 1 THEN Append(powers, m) ELSE powers
            /\ pc' = "crt"
            /\ UNCHANGED <<m, p, step>>
    /\ UNCHANGED <<n, d, i, sums, result>>

\* one prime power: every idempotent so far, with and without e_q
Crt ==
    /\ pc = "crt"
    /\ IF i <= Len(powers)
       THEN LET q == powers[i]
                c == n \div q
                e == IF Mode = "noinverse" THEN c ELSE (c * Inv(c, q)) % n
            IN /\ sums' = sums \cup {(s + e) % n : s \in sums}
               /\ i' = i + 1
               /\ UNCHANGED <<result, pc>>
       ELSE /\ result' = IF Mode = "trivial" THEN Max(sums \ {1}) ELSE Max(sums)
            /\ pc' = "done"
            /\ UNCHANGED <<sums, i>>
    /\ UNCHANGED <<n, d, m, p, step, powers>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Scan \/ Small \/ Trial \/ Crt \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Scan \/ Small \/ Trial \/ Crt)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ d \in 0..MaxN
    /\ m \in 1..MaxN
    /\ result \in 0..MaxN
    /\ sums \subseteq 0..(MaxN - 1)
    /\ pc \in {"scan", "small", "trial", "crt", "done"}

\* the scan skips no answer: d(d + 1) >= n forces d >= isqrt(n), and every
\* scanned d failed, so the largest idempotent lies at distance d or more
ScanInv == pc = "scan" => n - M(n) >= d

\* the stripped prime powers and m multiply to n; m has no factor below p
TrialInv == pc = "trial" =>
    /\ Prod(powers) * m = n
    /\ \A q \in 2..(p - 1) : m % q # 0

\* the prime powers are coprime and multiply to n; sums holds 2^(i - 1)
\* idempotents, one per subset of the first i - 1 prime powers
CrtInv == pc = "crt" =>
    /\ Prod(powers) = n
    /\ \A s \in sums : Idempotent(s, n)
    /\ Cardinality(sums) = 2 ^ (i - 1)

FinalCorrect == pc = "done" => result = M(n)

Terminates == <>(pc = "done")
=============================================================================
