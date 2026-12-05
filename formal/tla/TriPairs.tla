------------------------------- MODULE TriPairs -------------------------------
(***************************************************************************)
(* The `tri_pairs` counts from library.toml as one state machine, checked  *)
(* against the specification on every n in 0..MaxLen.                       *)
(*                                                                         *)
(*   sum_{k=0}^{n-1} sum_{j=k}^{n-1} 1 = n(n+1)/2                          *)
(*                                                                         *)
(*   def tri_pairs_scan(n):             def tri_pairs_closed(n):           *)
(*       total = 0                          m = max(n, 0)                  *)
(*       for k in range(n):                 return m * (m + 1) // 2        *)
(*           for j in range(k, n):                                       *)
(*               total += 1                (m = n here: n >= 0 in TLC)     *)
(*       return total                                                    *)
(*                                                                         *)
(* tri_pairs_offset_scan (k, j over 1..n) visits the same n(n+1)/2 pairs.  *)
(* The machine walks the pairs one at a time (one Step per inner           *)
(* iteration); ClosedForm is the replacement and Oracle counts the pair    *)
(* set independently, so FinalCorrect is the identity itself.               *)
(*                                                                         *)
(* Decoy = FALSE is tri_pairs_closed.                                      *)
(* Decoy = TRUE  is tri_pairs_shift_decoy: (n+1)(n+2)/2, the closed form    *)
(* of the inclusive bounds (TriPairsIncl), one shift too far; n = 0 already *)
(* counts the pair (0, 0) (TriPairs_decoy.cfg).                             *)
(*                                                                         *)
(* TLC configs take no negative numbers, so n >= 0 only; the Python specs   *)
(* also check n < 0, where the ranges are empty and the closed form        *)
(* clamps m to 0.                                                          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, Decoy

\* tri_pairs_closed: m = max(n, 0); m * (m + 1) // 2, with m = n (n >= 0).
ClosedForm(n) == (n * (n + 1)) \div 2

\* Checked(n): the formula of the decoy when Decoy (tri_pairs_shift_decoy).
Checked(n) == IF Decoy THEN ((n + 1) * (n + 2)) \div 2 ELSE ClosedForm(n)

\* oracle_tri_pairs: |{(k, j) : 0 <= k <= j < n}|, by set cardinality.
Oracle(n) == Cardinality({<<i, j>> \in (0..(n - 1)) \X (0..(n - 1)) : i <= j})

VARIABLES n, k, j, count
vars == <<n, k, j, count>>

Init ==
    /\ n \in 0..MaxLen
    /\ k = 0
    /\ j = 0
    /\ count = 0

\* Inner loop body: one more pair (k, j).
Step ==
    /\ j < n
    /\ count' = count + 1
    /\ j' = j + 1
    /\ UNCHANGED <<n, k>>

\* Inner range exhausted: outer k + 1, inner restarts at j = k + 1.
Advance ==
    /\ j >= n
    /\ k < n
    /\ k' = k + 1
    /\ j' = k + 1
    /\ UNCHANGED <<n, count>>

Done == k >= n /\ UNCHANGED vars

Next == Step \/ Advance \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Advance)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ k \in 0..MaxLen
    /\ j \in 0..MaxLen
    /\ count \in 0..MaxLen * MaxLen

\* count is the pairs visited so far: k full outer rows plus j - k of row k.
\* The finished rows sum to k * n - k(k-1)/2; at k = n it is n(n+1)/2.
CountExact == count = k * n - (k * (k - 1)) \div 2 + (j - k)

\* The loop counts exactly the definition, and the closed form with it.
ResultCorrect == k >= n => count = Oracle(n)
FinalCorrect == k >= n => count = Checked(n)

\* One pair per Step: the double loop runs n(n+1)/2 <= n^2 steps.
TripBound == count <= n * n

Terminates == <>(k >= n)
=============================================================================
