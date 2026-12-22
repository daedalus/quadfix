------------------------------ MODULE PairwiseXorSum ------------------------------
(***************************************************************************)
(* xor_bits from library.toml as a state machine, checked against the       *)
(* `pairwise_xor_sum` specification on every list of length <= MaxLen over  *)
(* 0..MaxVal. One step per bit b counts the items with that bit set and      *)
(* adds ones * (n - ones) * 2^b.                                            *)
(*                                                                          *)
(* SameBit = TRUE adds ones * ones instead (xor_same_decoy): <<3, 3>> gives *)
(* 12, not 0 (PairwiseXorSum_decoy.cfg). Negative items are checked in      *)
(* Python only: the per-bit count assumes no sign extension.                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxVal, SameBit

Vals == 0..MaxVal
Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Bit(x, b) == (x \div (2 ^ b)) % 2
Ones(a, b) == Cardinality({i \in 1..Len(a) : Bit(a[i], b) = 1})

RECURSIVE Xor(_, _)
Xor(x, y) == IF x = 0 /\ y = 0 THEN 0
             ELSE (((x % 2) + (y % 2)) % 2) + 2 * Xor(x \div 2, y \div 2)

RECURSIVE Row(_, _, _), Pairs(_, _)
Row(a, j, i) == IF i = 0 THEN 0 ELSE Row(a, j, i - 1) + Xor(a[i], a[j])
Pairs(a, m) == IF m = 0 THEN 0 ELSE Pairs(a, m - 1) + Row(a, m, m - 1)

Oracle(a) == Pairs(a, Len(a))

\* the per-bit contribution of bits 0..k-1
RECURSIVE Contribution(_, _)
Contribution(a, k) == IF k = 0 THEN 0
                      ELSE Contribution(a, k - 1)
                           + Ones(a, k - 1) * (Len(a) - Ones(a, k - 1)) * 2 ^ (k - 1)

VARIABLES a, b, total, out, pc
vars == <<a, b, total, out, pc>>

Init ==
    /\ a \in Inputs
    /\ b = 0
    /\ total = 0
    /\ out = 0
    /\ pc = "bits"

Step ==
    /\ pc = "bits" /\ b <= MaxVal
    /\ total' = total
                + (IF SameBit THEN Ones(a, b) * Ones(a, b)
                   ELSE Ones(a, b) * (Len(a) - Ones(a, b))) * 2 ^ b
    /\ b' = b + 1
    /\ UNCHANGED <<a, out, pc>>

Finish ==
    /\ pc = "bits" /\ b > MaxVal
    /\ out' = total
    /\ pc' = "done"
    /\ UNCHANGED <<a, b, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ b \in 0..MaxVal + 1
    /\ total \in 0..(2 ^ (MaxVal + 1)) * MaxLen * MaxLen
    /\ out \in 0..(2 ^ (MaxVal + 1)) * MaxLen * MaxLen
    /\ pc \in {"bits", "done"}

\* after b bits the total is exactly those bits' pair contributions
Partial == total = Contribution(a, b)

FinalCorrect == pc = "done" => out = Oracle(a)

Terminates == <>(pc = "done")
====================================================================================
