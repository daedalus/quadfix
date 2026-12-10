------------------------ MODULE PowerOfTwoWithPrefix ------------------------
(***************************************************************************)
(* power_of_two_with_prefix_log from library.toml as a state machine,      *)
(* checked against the n-th j < limit whose 2^j starts with the digits of  *)
(* L, -1 if fewer (oracle_power_of_two_with_prefix), for every L in        *)
(* 1..MaxL, n in 1..MaxN and limit in Limits (at most 31: TLC integers     *)
(* stop at 2^31).                                                          *)
(*                                                                         *)
(*   for j in range(limit):                                                *)
(*       f = frac(j * log10 2)            (a float, slightly off)          *)
(*       if f is more than a margin from every bound:                      *)
(*           hit = x >= d - 1 and lo <= f < hi                             *)
(*       else: hit = decided exactly                                       *)
(*       if hit: c += 1; if c == n: return j                               *)
(*   return -1                                                             *)
(*                                                                         *)
(* The fractional part is modelled in integers as the leading K + 1        *)
(* digits of 2^j, Mant(j) in [10^K, 10^(K+1)); the bounds are              *)
(* L * 10^(K - d + 1) and (L + 1) * 10^(K - d + 1), and 10^K and           *)
(* 10^(K+1) where the digit count turns over. The float is any value       *)
(* within Err of Mant(j), chosen afresh at every step; it is trusted only  *)
(* more than Eps from every bound. With Err < Eps every step decides as    *)
(* the exact test does (the library's 1e-7 error under its 1e-6 margin).   *)
(* The decimal tier is a second band of the same shape and is not          *)
(* modelled separately. Start = 1 begins the walk at j = 1, which is       *)
(* power_of_two_with_prefix_from_one_decoy. TLC should report a violation  *)
(* (PowerOfTwoWithPrefix_decoy.cfg): (1, 1, 7) gives 4.                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxL, MaxN, Limits, K, Err, Eps, Start

Top == 30

ASSUME Limits \subseteq 0..(Top + 1)

\* the number of decimal digits of 1 <= x < 2^31 (10^10 itself is out of TLC's range)
Digits(x) == CHOOSE D \in 1..10 : 10^(D - 1) <= x /\ (D = 10 \/ x < 10^D)

\* 2^j starts with the digits of L: 2^j in [L * 10^m, (L + 1) * 10^m) for some m >= 0,
\* compared as 2^j \div 10^m = L to stay inside TLC's integers
Exact(L, j) == LET p == 2^j
                   m == Digits(p) - Digits(L)
               IN m >= 0 /\ p \div 10^m = L

Hits(L) == {j \in 0..Top : Exact(L, j)}

\* the n-th smallest hit below lim, -1 if there are fewer
Oracle(L, n, lim) == LET below == {j \in Hits(L) : j < lim}
                     IN IF Cardinality(below) < n THEN -1
                        ELSE CHOOSE j \in below : Cardinality({i \in below : i <= j}) = n

\* the leading K + 1 digits of 2^j
Mant(j) == LET p == 2^j
               D == Digits(p)
           IN IF D - 1 >= K THEN p \div 10^(D - 1 - K) ELSE p * 10^(K - D + 1)

Lo(L) == L * 10^(K - Digits(L) + 1)
Hi(L) == (L + 1) * 10^(K - Digits(L) + 1)

Abs(x) == IF x < 0 THEN -x ELSE x

\* the float's verdict, trusted away from the bounds, exact near them
Decide(L, j, a) ==
    IF /\ Abs(a - Lo(L)) > Eps /\ Abs(a - Hi(L)) > Eps
       /\ Abs(a - 10^K) > Eps /\ Abs(a - 10^(K + 1)) > Eps
    THEN Digits(2^j) >= Digits(L) /\ Lo(L) <= a /\ a < Hi(L)
    ELSE Exact(L, j)

VARIABLES L, n, lim, j, c, out, pc
vars == <<L, n, lim, j, c, out, pc>>

Init ==
    /\ L \in 1..MaxL
    /\ n \in 1..MaxN
    /\ lim \in Limits
    /\ j = Start
    /\ c = 0
    /\ out = -1
    /\ pc = "walk"

Step ==
    /\ pc = "walk"
    /\ IF j < lim
       THEN \E a \in (Mant(j) - Err)..(Mant(j) + Err) :
               IF Decide(L, j, a)
               THEN IF c + 1 = n
                    THEN /\ c' = c + 1 /\ out' = j /\ pc' = "done" /\ UNCHANGED j
                    ELSE /\ c' = c + 1 /\ j' = j + 1 /\ UNCHANGED <<out, pc>>
               ELSE /\ j' = j + 1 /\ UNCHANGED <<c, out, pc>>
       ELSE /\ pc' = "done" /\ UNCHANGED <<j, c, out>>
    /\ UNCHANGED <<L, n, lim>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ L \in 1..MaxL
    /\ n \in 1..MaxN
    /\ j \in 0..(Top + 1)
    /\ c \in 0..MaxN
    /\ pc \in {"walk", "done"}

\* the scaled mantissa decides exactly as the digit test does
MantExact == \A i \in 0..Top : Exact(L, i) <=> (Digits(2^i) >= Digits(L) /\ Lo(L) <= Mant(i) /\ Mant(i) < Hi(L))

\* any float within Err decides as the exact test does
Trusted == pc = "walk" /\ j < lim =>
               \A a \in (Mant(j) - Err)..(Mant(j) + Err) : Decide(L, j, a) = Exact(L, j)

\* the count = the hits below j
Running == pc = "walk" => c = Cardinality({i \in Hits(L) : i < j})

FinalCorrect == pc = "done" => out = Oracle(L, n, lim)

\* the walk stops at the limit and never passes the answer
InRange == /\ j <= lim \/ j = Start
           /\ pc = "walk" /\ Oracle(L, n, lim) >= 0 => j <= Oracle(L, n, lim)

Terminates == <>(pc = "done")
=============================================================================
