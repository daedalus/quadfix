---------------------------- MODULE CatalyticBP ----------------------------
(***************************************************************************)
(* An m-catalytic branching program (Definition 6 of the Cook-Mertz        *)
(* tree-evaluation paper, equivalently an amortized branching program),    *)
(* built from a register program as in Proposition 12: f = x1 AND x2 on    *)
(* two bits, computed cleanly into the register B over GF(2) by the       *)
(* Ben-Or/Cleve four-instruction program                                   *)
(*                                                                         *)
(*   A <- A + x1;  B <- B + A * x2;  A <- A + x1;  B <- B + A * x2       *)
(*                                                                         *)
(* (the third and fourth instructions restore A and cancel the junk term  *)
(* out of B; each input bit is read twice, so the program is not           *)
(* read-once). The sources are the register assignments with B = 0        *)
(* (m = |F| ^ #registers / 2 = 2 of them, the junk a in A); every layer   *)
(* is the whole set of register assignments, so the two sources share     *)
(* all four internal layers - the amortization. The walk reads the        *)
(* input bit the current instruction names and moves to the next layer;   *)
(* TLC checks that every source under every input ends at the sink        *)
(* labeled (source, f(x)).                                                *)
(*                                                                         *)
(* Mode = "nocancel" drops the third and fourth instructions (the         *)
(* plausible two-instruction rewrite): the junk in A reaches B, so        *)
(* source a = 1 under input (0, 1) lands on the sink labeled (1, 1),      *)
(* not (1, 0) (CatalyticBP_decoy.cfg).                                    *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Mode

Steps == IF Mode = "nocancel" THEN 2 ELSE 4

VARIABLES a0, x1, x2, pc, A, B
vars == <<a0, x1, x2, pc, A, B>>

Init ==
    /\ a0 \in {0, 1}
    /\ x1 \in {0, 1} /\ x2 \in {0, 1}
    /\ pc = 1
    /\ A = a0 /\ B = 0

\* one instruction per step, reading the bit the instruction names
Step ==
    /\ pc <= Steps
    /\ IF pc = 1
       THEN /\ A' = (A + x1) % 2
            /\ UNCHANGED B
       ELSE IF pc = 2
       THEN /\ B' = (B + A * x2) % 2
            /\ UNCHANGED A
       ELSE IF pc = 3
       THEN /\ A' = (A + x1) % 2
            /\ UNCHANGED B
       ELSE /\ B' = (B + A * x2) % 2
            /\ UNCHANGED A
    /\ pc' = pc + 1
    /\ UNCHANGED <<a0, x1, x2>>

Done == pc > Steps /\ UNCHANGED vars
Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a0 \in {0, 1}
    /\ x1 \in {0, 1} /\ x2 \in {0, 1}
    /\ pc \in 1..Steps + 1
    /\ A \in {0, 1} /\ B \in {0, 1}

\* the catalytic premise: the junk register A is restored at the end
JunkRestored == pc > Steps => A = a0

\* every source under every input ends at the sink labeled (source, f(x)):
\* the final assignment is (a0, f(x)), so the walk from source a0 reads
\* its own label back and the output register names f(x)
FinalCorrect == pc > Steps => B = (x1 * x2) % 2

Terminates == <>(pc > Steps)
=============================================================================
