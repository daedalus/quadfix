-------------------------- MODULE SubarraySumsTotal -------------------------
(***************************************************************************)
(* subarray_sums_total_closed from library.toml (int path) as a state      *)
(* machine, checked against the `subarray_sums_total` specification on     *)
(* every list of length <= MaxLen over Vals. Positions are 1-based, so     *)
(* a[i] lies in i * (n - i + 1) runs (Python: (i + 1) * (n - i)).          *)
(*                                                                         *)
(*   return sum(x * (i + 1) * (n - i) for i, x in enumerate(a))            *)
(*                                                                         *)
(* Decoy = TRUE is subarray_sums_total_short_decoy: one end too few,       *)
(* i * (n - i) (SubarraySumsTotal_decoy.cfg).                              *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Sum(_, _, _)
Sum(a, lo, hi) == IF lo > hi THEN 0 ELSE a[lo] + Sum(a, lo + 1, hi)

RECURSIVE Runs(_, _, _)
\* sum of Sum(a, lo, j) over lo <= j <= n, for every lo from the given one
Runs(a, lo, j) == IF lo > Len(a) THEN 0
                  ELSE IF j > Len(a) THEN Runs(a, lo + 1, lo + 1)
                  ELSE Sum(a, lo, j) + Runs(a, lo, j + 1)

\* oracle_subarray_sums_total: sum of the sums of every non-empty run
Oracle(a) == Runs(a, 1, 1)

VARIABLES a, i, res
vars == <<a, i, res>>

Init == a \in Inputs /\ i = 1 /\ res = 0

Ends(k) == IF Decoy THEN Len(a) - k ELSE Len(a) - k + 1

Step ==
    /\ i <= Len(a)
    /\ res' = res + a[i] * i * Ends(i)
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ res \in Int

\* res is the total of the runs that start before i, each run counted where it starts:
\* a run [lo, hi] with lo < i contributes a[q] for q in lo..hi; grouped by item instead,
\* items before i have all their runs counted
PrefixItems == ~Decoy => res = Sum([q \in 1..(i - 1) |-> a[q] * q * (Len(a) - q + 1)], 1, i - 1)

FinalCorrect == i > Len(a) => res = Oracle(a)

Terminates == <>(i > Len(a))
=============================================================================
