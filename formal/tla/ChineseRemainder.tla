----------------------- MODULE ChineseRemainder -----------------------
(***************************************************************************)
(* crt_merge as a state machine: one transition per congruence merges the  *)
(* running solution x (mod m) with rs[i] (mod ms[i]) through the extended *)
(* gcd, exactly as in the Python impl. Checked against the oracle (the    *)
(* smallest x in 0..Prod with every congruence, -1 for none) for every     *)
(* system of up to MaxN congruences over moduli 1..MaxM and residues       *)
(* 0..MaxR. Mode = "unchecked" is crt_unchecked_decoy (no consistency     *)
(* check): TLC should report a violation of FinalCorrect.                  *)
(* Mode = "modcheck" is crt_modcheck_decoy (x % m == r with the residue   *)
(* unreduced): the scan never finds x for a residue >= m.                  *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxN, MaxM, MaxR, Mode

RECURSIVE Egcd(_, _, _, _)
Egcd(u, v, s0, s1) ==
    IF v = 0 THEN <<u, s0>>
    ELSE LET q == u \div v IN Egcd(v, u - q * v, s1, s0 - q * s1)

RECURSIVE ProdFrom(_, _)
ProdFrom(ms, i) == IF i = 0 THEN 1 ELSE ms[i] * ProdFrom(ms, i - 1)

RECURSIVE AllCongruent(_, _, _, _)
AllCongruent(rs, ms, i, n) ==
    IF i > n THEN TRUE
    ELSE (AllCongruent(rs, ms, i + 1, n)) /\ (ms[i] \in 1..MaxM) /\ (rs[i] \in 0..MaxR)

\* the oracle: smallest x in 0..Prod(ms) with every congruence, -1 for none
Oracle(rs, ms, n) ==
    LET total == ProdFrom(ms, n)
        Good == {x \in 0..total :
                  \A j \in 1..n : (x - rs[j]) % ms[j] = 0}
    IN IF Good = {} THEN -1 ELSE CHOOSE v \in Good : \A w \in Good : v <= w

VARIABLES n, rs, ms, i, x, m, pc
vars == <<n, rs, ms, i, x, m, pc>>

Init ==
    /\ n \in 1..MaxN
    /\ rs \in [1..n -> 0..MaxR]
    /\ ms \in [1..n -> 1..MaxM]
    /\ IF Mode = "modcheck"
       THEN /\ pc = "scan" /\ i = 0 /\ x = -1 /\ m = 1
       ELSE /\ pc = "merge" /\ i = 1 /\ x = 0 /\ m = 1

\* crt_merge: one congruence at a time through the extended gcd
MergeStep ==
    /\ pc = "merge"
    /\ i <= n
    /\ LET e == Egcd(m, ms[i], 1, 0)
           g == e[1]
           s == e[2]
           nn == ms[i] \div g
           c == (rs[i] - x) \div g
           k == (c * (s % nn)) % nn
       IN IF Mode # "unchecked" /\ (rs[i] - x) % g # 0
          THEN /\ pc' = "none" /\ x' = -1
               /\ UNCHANGED <<i, m>>
          ELSE /\ x' = x + m * k
               /\ m' = m * nn
               /\ i' = i + 1
               /\ pc' = "merge"
    /\ UNCHANGED <<n, rs, ms>>

MergeDone ==
    /\ pc = "merge"
    /\ i > n
    /\ pc' = "done"
    /\ UNCHANGED <<n, rs, ms, i, x, m>>

\* crt_modcheck_decoy: x = 0, 1, ... until x % m == r holds everywhere
ScanStep ==
    /\ pc = "scan"
    /\ LET total == ProdFrom(ms, n)
       IN IF i > total
          THEN /\ pc' = "none" /\ x' = -1
               /\ UNCHANGED <<n, rs, ms, i, m>>
          ELSE IF \A j \in 1..n : i % ms[j] = rs[j]
          THEN /\ pc' = "done" /\ x' = i
               /\ UNCHANGED <<n, rs, ms, i, m>>
          ELSE /\ i' = i + 1
               /\ UNCHANGED <<n, rs, ms, x, m, pc>>

Finish == pc \in {"done", "none"} /\ UNCHANGED vars

Step == MergeStep \/ MergeDone \/ ScanStep
Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

TypeOK ==
    /\ n \in 1..MaxN
    /\ rs \in [1..n -> 0..MaxR]
    /\ ms \in [1..n -> 1..MaxM]
    /\ pc \in {"merge", "scan", "done", "none"}
    /\ (pc = "scan" => i \in 0..(ProdFrom(ms, n) + 1))
    /\ (pc = "merge" => i \in 1..(MaxN + 1))

\* the running solution satisfies every congruence merged so far
PartialCorrect ==
    pc = "merge" =>
        /\ x < m
        /\ \A j \in 1..(i - 1) : x % ms[j] = rs[j] % ms[j]

FinalCorrect == pc \in {"done", "none"} => x = Oracle(rs, ms, n)

Terminates == <>(pc \in {"done", "none"})
=============================================================================
