-------------------------- MODULE LongestPrimeRunSum --------------------------
(***************************************************************************)
(*                                                                        *)
(* longest_prime_run_sum_running from library.toml as a state machine,     *)
(* checked against the first longest run of consecutive items with a prime *)
(* total <= L (oracle_longest_prime_run_sum) for every list over 0..MaxV  *)
(* of length <= MaxN and every L in 0..MaxL.                              *)
(*                                                                        *)
(*   best, best_len = -1, 0                                               *)
(*   for i in 0..len(a) - 1:                                              *)
(*       total = 0                                                        *)
(*       for j in i..len(a) - 1:                                          *)
(*           total += a[j]; if total > L: break                           *)
(*           if j - i + 1 > best_len and prime(total):                    *)
(*               best_len, best = j - i + 1, total                        *)
(*                                                                        *)
(* One add per (i, j) pair, one check per added item (the primality test   *)
(* scans the divisors up to sqrt, as in the library). The non-list /      *)
(* non-int fallback that keeps the reference scan is not modelled.         *)
(* First = 1 records the first qualifying run instead of the longest,     *)
(* which is longest_prime_run_sum_first_decoy. TLC should report a        *)
(* violation (LongestPrimeRunSum_decoy.cfg): a = <<2, 1>> with L = 3       *)
(* gives 2, not 3. -1 is the library's None.                              *)
(*                                                                        *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS MaxV, MaxN, MaxL, First

Vals == 0..MaxV

\* every list over Vals of length <= n, as in FilterIn
Seqs(n) == UNION { [1..m -> Vals] : m \in 0..n }

\* primality by trial division, as in the library
Prime(m) ==
    m >= 2 /\ \A d \in 2..(m - 1) : d * d > m \/ m % d # 0

RECURSIVE SumAux(_, _, _, _)
SumAux(a, s, e, acc) == IF e < s THEN acc ELSE SumAux(a, s, e - 1, acc + a[e + 1])

\* the total of a[s..e] (0-based, from the definition)
Sum(a, s, e) == SumAux(a, s, e, 0)

\* (length, start, total) of every run with a prime total <= L
RunRecs(a, L) ==
    { <<p[1] - p[2] + 1, p[2], Sum(a, p[2], p[1])>> :
        p \in { q \in (0..(Len(a) - 1)) \X (0..(Len(a) - 1)) :
                 q[2] <= q[1] /\ Sum(a, q[2], q[1]) <= L /\ Prime(Sum(a, q[2], q[1])) } }

\* the total of the first of the longest qualifying runs, -1 if none
Oracle(a, L) ==
    IF RunRecs(a, L) = {} THEN -1
    ELSE LET longest == CHOOSE r \in RunRecs(a, L) : \A u \in RunRecs(a, L) : r[1] >= u[1]
             starts == {r \in RunRecs(a, L) : r[1] = longest[1]}
             first == CHOOSE r \in starts : \A u \in starts : r[2] <= u[2]
         IN first[3]

VARIABLES a, L, i, j, total, best, best_len, pc
vars == <<a, L, i, j, total, best, best_len, pc>>

Init ==
    /\ a \in Seqs(MaxN)
    /\ L \in 0..MaxL
    /\ i = 0
    /\ j = 0
    /\ total = 0
    /\ best = -1
    /\ best_len = 0
    /\ pc = "outer"

Outer ==
    /\ pc = "outer"
    /\ IF i < Len(a)
       THEN /\ j' = i
            /\ total' = 0
            /\ pc' = "inner"
            /\ UNCHANGED <<a, L, i, best, best_len>>
       ELSE pc' = "done" /\ UNCHANGED <<a, L, i, j, total, best, best_len>>

Inner ==
    /\ pc = "inner"
    /\ IF j < Len(a)
       THEN /\ total' = total + a[j + 1]
            /\ j' = j + 1
            /\ pc' = "check"
            /\ UNCHANGED <<a, L, i, best, best_len>>
       ELSE /\ i' = i + 1
            /\ pc' = "outer"
            /\ UNCHANGED <<a, L, j, total, best, best_len>>

Check ==
    /\ pc = "check"
    /\ IF total > L
       THEN /\ i' = i + 1
            /\ pc' = "outer"
            /\ UNCHANGED <<a, L, j, total, best, best_len>>
       ELSE /\ IF First = 1
               THEN /\ best' = IF best = -1 /\ Prime(total) THEN total ELSE best
                    /\ UNCHANGED best_len
               ELSE IF j - i > best_len /\ Prime(total)
                    THEN /\ best' = total
                         /\ best_len' = j - i
                    ELSE UNCHANGED <<best, best_len>>
            /\ pc' = "inner"
            /\ UNCHANGED <<a, L, i, j, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == Outer \/ Inner \/ Check \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Outer \/ Inner \/ Check)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Seqs(MaxN)
    /\ L \in 0..MaxL
    /\ i \in 0..MaxN
    /\ j \in 0..MaxN
    /\ total \in 0..(MaxN * MaxV)
    /\ best \in (-1)..(MaxN * MaxV)
    /\ best_len \in 0..MaxN
    /\ pc \in {"outer", "inner", "check", "done"}

\* the record is always the total of a qualifying run
BestIsARun == best >= 0 => \E r \in RunRecs(a, L) : r[3] = best

FinalCorrect == pc = "done" => best = Oracle(a, L)

Terminates == <>(pc = "done")
=============================================================================
