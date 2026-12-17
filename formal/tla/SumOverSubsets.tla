---------------------------- MODULE SumOverSubsets ---------------------------
(***************************************************************************)
(* sos_dp as a state machine: one pass per bit over every mask, each mask   *)
(* adding its partner with the bit cleared. Checked against the subset-sum  *)
(* oracle for every weight function over the masks of 1..Bits.             *)
(* Superset = TRUE is sos_superset_decoy (the update runs the other way),   *)
(* UseA = TRUE is sos_original_decoy (the original weights are read         *)
(* instead of the table). Either should make TLC report a violation.        *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Bits, Vals, Superset, UseA

Masks == SUBSET (1..Bits)

VARIABLES a, f, bit, pc
vars == <<a, f, bit, pc>>

Init ==
    /\ a \in [Masks -> Vals]
    /\ f = a
    /\ bit = 1
    /\ pc = "loop"

\* one whole pass of one bit: every mask with the bit adds its partner
Pass(g, b) ==
    [mask \in Masks |->
        IF Superset
        THEN IF b \in mask THEN g[mask] ELSE g[mask] + g[mask \cup {b}]
        ELSE IF b \in mask
             THEN g[mask] + (IF UseA THEN a[mask \ {b}] ELSE g[mask \ {b}])
             ELSE g[mask]]

Step ==
    /\ pc = "loop"
    /\ bit <= Bits
    /\ f' = Pass(f, bit)
    /\ bit' = bit + 1
    /\ UNCHANGED <<a, pc>>

Finish ==
    /\ pc = "loop"
    /\ bit = Bits + 1
    /\ pc' = "done"
    /\ UNCHANGED <<a, f, bit>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in [Masks -> Vals]
    /\ \A mask \in Masks : f[mask] \in Int
    /\ bit \in 1..Bits + 1
    /\ pc \in {"loop", "done"}

RECURSIVE SumMasks(_)
SumMasks(S) ==
    IF S = {} THEN 0
    ELSE LET m == CHOOSE x \in S : TRUE
         IN a[m] + SumMasks(S \ {m})

\* after bits 1..bit-1 were processed: f[mask] sums the a[sub] whose sub can
\* differ from mask only on processed bits
Inv ==
    \A mask \in Masks :
        f[mask] = SumMasks({sub \in Masks : sub \subseteq mask /\ \A q \in bit..Bits : (q \in sub) = (q \in mask)})

FinalCorrect ==
    pc = "done" => f = [mask \in Masks |-> SumMasks(SUBSET mask)]
=============================================================================
