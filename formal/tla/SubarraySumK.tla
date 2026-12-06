----------------------------- MODULE SubarraySumK ----------------------------
(***************************************************************************)
(* subk_prefix from library.toml (int path) as a state machine, checked    *)
(* against the `subarray_sum_k` specification on every input of length <=  *)
(* MaxLen over Vals and every k in Ks.                                     *)
(*                                                                         *)
(*   seen = {0: 1}; total = 0; count = 0                                   *)
(*   for x in a:                                                           *)
(*       total += x                                                        *)
(*       count += seen.get(total - k, 0)                                   *)
(*       seen[total] = seen.get(total, 0) + 1                              *)
(*   return count                                                          *)
(*                                                                         *)
(* The dict is a function over every sum that can occur; a key outside     *)
(* that range was never inserted, so `get` returns 0.                      *)
(*                                                                         *)
(* NoSeed = FALSE is subk_prefix.                                          *)
(* NoSeed = TRUE  is subk_noseed_decoy: seen starts empty, so runs that    *)
(* begin at index 0 are never counted (SubarraySumK_decoy.cfg). The        *)
(* sliding-window decoy is checked in Python.                              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, NoSeed

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..2
Ks == -2..3
Sums == (-MaxLen)..(2 * MaxLen)

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _, _)
Sum(a, p, q) == IF p > q THEN 0 ELSE a[p] + Sum(a, p + 1, q)

\* oracle_subarray_sum_k over a[1..m]: non-empty runs a[p..q] that sum to k.
Oracle(a, k, m) ==
    Cardinality({ pq \in (1..m) \X (1..m) : pq[1] <= pq[2] /\ Sum(a, pq[1], pq[2]) = k })

Lookup(seen, s) == IF s \in Sums THEN seen[s] ELSE 0

VARIABLES a, k, i, total, seen, count
vars == <<a, k, i, total, seen, count>>

Init ==
    /\ a \in Inputs
    /\ k \in Ks
    /\ i = 1
    /\ total = 0
    /\ seen = [s \in Sums |-> IF s = 0 /\ ~NoSeed THEN 1 ELSE 0]
    /\ count = 0

Step ==
    /\ i <= Len(a)
    /\ LET t == total + a[i]
       IN /\ total' = t
          /\ count' = count + Lookup(seen, t - k)
          /\ seen' = [seen EXCEPT ![t] = @ + 1]
    /\ i' = i + 1
    /\ UNCHANGED <<a, k>>

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in Ks
    /\ i \in 1..(MaxLen + 1)
    /\ total \in Sums
    /\ seen \in [Sums -> Nat]

\* count is the answer for the prefix scanned so far.
CountIsOracle == count = Oracle(a, k, i - 1)

\* seen[s] is the number of prefixes a[1..j], 0 <= j < i, whose sum is s.
SeenIsPrefixCounts ==
    \A s \in Sums : seen[s] = Cardinality({ j \in 0..(i - 1) : Sum(a, 1, j) = s })

FinalCorrect == i > Len(a) => count = Oracle(a, k, Len(a))

Terminates == <>(i > Len(a))
=============================================================================
