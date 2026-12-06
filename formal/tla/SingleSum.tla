------------------------------- MODULE SingleSum -------------------------------
(***************************************************************************)
(* single_sum_scan from library.toml as a state machine, checked against  *)
(* the `single_sum` specification on every n in 0..MaxN, every row-bound  *)
(* function g in [0..MaxN-1 -> 0..MaxG] and every term function f in      *)
(* [Pairs -> Vals].                                                        *)
(*                                                                         *)
(*   sum_{k=0}^{n-1} sum_{j=k}^{g(k)-1} f(k, j)                            *)
(*   (a row with g(k) <= k holds no terms; g(k) may exceed n)              *)
(*                                                                         *)
(*   def single_sum_scan(n, g, f):                                         *)
(*       total = 0; k = 0; j = 0                                           *)
(*       while k < n:                                                      *)
(*           end = g(k)                                                    *)
(*           while j < end:                                                *)
(*               total += f(k, j); j += 1                                  *)
(*           k += 1; j = k                                                *)
(*       return total                                                      *)
(*                                                                         *)
(* The machine walks the staircase pairs one at a time (one Step per inner *)
(* iteration). Oracle sums the pair set independently, and TotalExact is   *)
(* the running invariant: total is the sum over the pairs already visited. *)
(*                                                                         *)
(* Strict = TRUE is single_sum_strict_decoy (k < j: every row starts at    *)
(* k + 1, so the diagonal pair is dropped; n = 1, g[0] = 1,                *)
(* f[<<0, 0>>] = 1 already violates FinalCorrect).                          *)
(*                                                                         *)
(* TLC configs take no negative numbers, so n >= 0 and g >= 0 only; the    *)
(* Python specs also check n < 0 and g(k) < 0, where the ranges are empty. *)
(* Python's g and f are arbitrary callables; the model enumerates every g  *)
(* and every f up to the bounds instead.                                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, MaxG, Vals, Strict

\* the staircase pairs (k <= j) that any term f is ever called on
Pairs == {<<k, j>> \in (0..(MaxN - 1)) \X (0..(MaxG - 1)) : k <= j}

\* the decoy drops the diagonal: every row starts one past k
Diag == IF Strict THEN 1 ELSE 0

\* oracle_single_sum: the sum of f over the staircase region.
Region(n, g) == {<<k, j>> \in Pairs : k < n /\ j < g[k]}

RECURSIVE SumSet(_, _)
SumSet(s, f) == IF s = {} THEN 0
                 ELSE LET p == CHOOSE q \in s : TRUE
                      IN f[p] + SumSet(s \ {p}, f)

Oracle(n, g, f) == SumSet(Region(n, g), f)

VARIABLES n, g, f, k, j, total, trips
vars == <<n, g, f, k, j, total, trips>>

Init ==
    /\ n \in 0..MaxN
    /\ g \in [0..(MaxN - 1) -> 0..MaxG]
    /\ f \in [Pairs -> Vals]
    /\ k = 0
    /\ j = Diag
    /\ total = 0
    /\ trips = 0

\* Inner loop body: one more staircase pair (k, j).
Step ==
    /\ k < n
    /\ j < g[k]
    /\ total' = total + f[<<k, j>>]
    /\ trips' = trips + 1
    /\ j' = j + 1
    /\ UNCHANGED <<n, g, f, k>>

\* Inner range exhausted: outer k + 1, inner restarts at k (+ Diag: the
\* decoy skips the diagonal pair).
Advance ==
    /\ k < n
    /\ j >= g[k]
    /\ k' = k + 1
    /\ j' = k' + Diag
    /\ UNCHANGED <<n, g, f, total, trips>>

Done == k >= n /\ UNCHANGED vars

Next == Step \/ Advance \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Advance)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ g \in [0..(MaxN - 1) -> 0..MaxG]
    /\ f \in [Pairs -> Vals]
    /\ k \in 0..MaxN
    /\ j \in 0..(MaxN + 1)
    /\ total \in Int
    /\ trips \in 0..Cardinality(Pairs)

\* The pairs already visited: every pair of the finished rows, plus the
\* current row up to j (from k + Diag on).
Visited ==
    {<<kk, jj>> \in Region(n, g) : kk < k /\ jj >= kk + Diag}
    \cup {<<kk, jj>> \in Region(n, g) : kk = k /\ jj >= k + Diag /\ jj < j}

\* total is the sum over the pairs visited so far, one Step per pair.
TotalExact == total = SumSet(Visited, f)
TripsExact == trips = Cardinality(Visited)

\* The loop computes exactly the definition; the strict decoy loses every
\* diagonal pair (e.g. n = 1, g[0] = 1, f[<<0, 0>>] = 1).
FinalCorrect == k >= n => total = Oracle(n, g, f)

\* One pair per Step: the double loop visits at most |Pairs| pairs.
TripsBound == trips <= Cardinality(Pairs)

Terminates == <>(k >= n)
=============================================================================
