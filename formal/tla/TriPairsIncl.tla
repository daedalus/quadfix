------------------------------ MODULE TriPairsIncl -----------------------------
(***************************************************************************)
(* The `tri_pairs_incl` counts from library.toml as one state machine,     *)
(* checked against the specification on every n in 0..MaxLen.              *)
(*                                                                         *)
(*   sum_{k=0}^{n} sum_{j=k}^{n} 1 = (n+1)(n+2)/2                         *)
(*                                                                         *)
(*   def tri_pairs_incl_scan(n):         def tri_pairs_incl_closed(n):      *)
(*       total = 0                          m = max(n + 1, 0)              *)
(*       for k in range(n + 1):             return m * (m + 1) // 2         *)
(*           for j in range(k, n + 1):                                   *)
(*               total += 1                (m = n + 1 here: n >= 0 in TLC)  *)
(*       return total                                                    *)
(*                                                                         *)
(* tri_pairs_incl_upper_scan (j over 0..k) is the transposed triangle: the *)
(* same pairs over 0..n, so the same count. The machine walks the pairs one *)
(* at a time (one Step per inner iteration); ClosedForm is the replacement *)
(* and Oracle counts the pair set independently, so FinalCorrect is the    *)
(* identity itself.                                                       *)
(*                                                                         *)
(* Decoy = FALSE is tri_pairs_incl_closed.                                 *)
(* Decoy = TRUE  is tri_pairs_incl_shift_decoy: n(n+1)/2, the closed form    *)
(* of the exclusive bounds (TriPairs), one shift short; n = 0 already      *)
(* counts the pair (0, 0) (TriPairsIncl_decoy.cfg).                         *)
(*                                                                         *)
(* TLC configs take no negative numbers, so n >= 0 only; the Python specs   *)
(* also check n < 0, where the ranges are empty and the closed form        *)
(* clamps m to 0.                                                          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, Decoy

\* tri_pairs_incl_closed: m = max(n + 1, 0); m * (m + 1) // 2, n >= 0 here.
ClosedForm(n) == ((n + 1) * (n + 2)) \div 2

\* Checked(n): the formula of the decoy when Decoy
\* (tri_pairs_incl_shift_decoy).
Checked(n) == IF Decoy THEN (n * (n + 1)) \div 2 ELSE ClosedForm(n)

\* oracle_tri_pairs_incl: |{(k, j) : 0 <= k <= j <= n}|, by set cardinality.
Oracle(n) == Cardinality({<<i, j>> \in (0..n) \X (0..n) : i <= j})

VARIABLES n, k, j, count
vars == <<n, k, j, count>>

Init ==
    /\ n \in 0..MaxLen
    /\ k = 0
    /\ j = 0
    /\ count = 0

\* Inner loop body: one more pair (k, j); j runs k..n inclusive.
Step ==
    /\ j <= n
    /\ count' = count + 1
    /\ j' = j + 1
    /\ UNCHANGED <<n, k>>

\* Inner range exhausted: outer k + 1, inner restarts at j = k + 1.
Advance ==
    /\ j > n
    /\ k <= n
    /\ k' = k + 1
    /\ j' = k + 1
    /\ UNCHANGED <<n, count>>

Done == k > n /\ UNCHANGED vars

Next == Step \/ Advance \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Advance)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ k \in 0..(MaxLen + 1)
    /\ j \in 0..(MaxLen + 1)
    /\ count \in 0..(MaxLen + 1) * (MaxLen + 1)

\* count is the pairs visited so far: k full outer rows plus j - k of row k.
\* The finished rows sum to k(n+1) - k(k-1)/2; at k = n+1 it is (n+1)(n+2)/2.
CountExact == count = k * (n + 1) - (k * (k - 1)) \div 2 + (j - k)

\* The loop counts exactly the definition, and the closed form with it.
ResultCorrect == k > n => count = Oracle(n)
FinalCorrect == k > n => count = Checked(n)

\* One pair per Step: the double loop runs (n+1)(n+2)/2 <= (n+1)^2 steps.
TripBound == count <= (n + 1) * (n + 1)

Terminates == <>(k > n)
=============================================================================
