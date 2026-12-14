------------------------- MODULE BalancedMobiusRanges -------------------------
(***************************************************************************)
(* balanced_mobius_ranges_prefix from library.toml as a state machine,     *)
(* checked against the summed interval balances (oracle_                   *)
(* balanced_mobius_ranges) for every n in 0..MaxN:                         *)
(*                                                                         *)
(*   for m in 1..n: pos[m] = pos[m-1] + (mu(m) = 1), neg[m] likewise      *)
(*   for a in 2..n, b in a..n:                                             *)
(*       total += (pos[b] - pos[a-1]) - (neg[b] - neg[a-1])                *)
(*                                                                         *)
(* One step per m, one per (a, b) pair. The Mobius table itself is built  *)
(* by trial division in the library; here Mu comes from its definition,    *)
(* as in MobiusUpto. SkipA = 1 subtracts the prefix at a instead of a - 1, *)
(* the range [a + 1, b], which is balanced_mobius_ranges_short_decoy. TLC  *)
(* should report a violation (BalancedMobiusRanges_decoy.cfg): n = 2 gives *)
(* 0, not -1.                                                              *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, SkipA

Squarefree(k) == \A q \in 2..k : k % (q * q) # 0

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* mu from its factor-parity definition
Mu(k) == IF ~Squarefree(k) THEN 0
         ELSE IF Cardinality({q \in 2..k : IsPrime(q) /\ k % q = 0}) % 2 = 0 THEN 1 ELSE -1

PosUpTo(k) == Cardinality({j \in 1..k : Mu(j) = 1})
NegUpTo(k) == Cardinality({j \in 1..k : Mu(j) = -1})

\* the balance of one interval: the mu = +1 count minus the mu = -1 count
PN(a, b) == (PosUpTo(b) - PosUpTo(a - 1)) - (NegUpTo(b) - NegUpTo(a - 1))

\* the sum over every interval [a, b] with 2 <= a <= b <= n, from the definition
RECURSIVE SumB(_, _, _)
SumB(n, a, b) == IF b > n THEN 0 ELSE PN(a, b) + SumB(n, a, b + 1)
RECURSIVE SumA(_, _)
SumA(n, a) == IF a > n THEN 0 ELSE SumB(n, a, a) + SumA(n, a + 1)
Oracle(n) == SumA(n, 2)

Bottom(a) == IF SkipA = 1 THEN a ELSE a - 1

VARIABLES n, m, a, b, pos, neg, total, pc
vars == <<n, m, a, b, pos, neg, total, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ pos = [k \in 0..n |-> 0]
    /\ neg = [k \in 0..n |-> 0]
    /\ m = 1
    /\ a = 2
    /\ b = 2
    /\ total = 0
    /\ pc = "prefix"

Prefix ==
    /\ pc = "prefix"
    /\ IF m <= n
       THEN /\ pos' = [k \in 0..n |-> IF k = m THEN pos[m - 1] + (IF Mu(m) = 1 THEN 1 ELSE 0)
                                         ELSE pos[k]]
            /\ neg' = [k \in 0..n |-> IF k = m THEN neg[m - 1] + (IF Mu(m) = -1 THEN 1 ELSE 0)
                                         ELSE neg[k]]
            /\ m' = m + 1
            /\ UNCHANGED pc
       ELSE pc' = "pairs" /\ UNCHANGED <<pos, neg, m>>
    /\ UNCHANGED <<n, a, b, total>>

Pairs ==
    /\ pc = "pairs"
    /\ IF a <= n
       THEN IF b <= n
            THEN /\ total' = total + (pos[b] - pos[Bottom(a)]) - (neg[b] - neg[Bottom(a)])
                 /\ b' = b + 1
                 /\ UNCHANGED <<a, pc>>
            ELSE /\ a' = a + 1
                 /\ b' = a + 1
                 /\ UNCHANGED <<total, pc>>
       ELSE pc' = "done" /\ UNCHANGED <<a, b, total>>
    /\ UNCHANGED <<n, m, pos, neg>>

Done == pc = "done" /\ UNCHANGED vars

Next == Prefix \/ Pairs \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Prefix \/ Pairs)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ m \in 1..(MaxN + 1)
    /\ a \in 2..(MaxN + 1)
    /\ b \in 2..(MaxN + 2)
    /\ pc \in {"prefix", "pairs", "done"}

\* entries below the scan cursor m are final, the rest still 0
PrefixPos == pc = "prefix" => \A k \in 0..n : pos[k] = IF k < m THEN PosUpTo(k) ELSE 0
PrefixNeg == pc = "prefix" => \A k \in 0..n : neg[k] = IF k < m THEN NegUpTo(k) ELSE 0

\* once the scan ends the prefixes are exact
PrefixesExact == pc # "prefix" => /\ \A k \in 0..n : pos[k] = PosUpTo(k)
                                   /\ \A e \in 0..n : neg[e] = NegUpTo(e)

FinalCorrect == pc = "done" => total = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
