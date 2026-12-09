------------------------------ MODULE Mode ------------------------------
(***************************************************************************)
(* mode_counter from library.toml as a state machine, checked against the  *)
(* `mode` specification (oracle_mode) on the fixed array <<A1, A2, A3, A4>>*)
(* with values in 0..3.                                                    *)
(*                                                                         *)
(*   top = 0; mask = 0                                                     *)
(*   for v in 0..3:                                                        *)
(*       c = occurrences of v in the array                                 *)
(*       if c > top: top = c; mask = bit(v)                                *)
(*       elif c = top: mask += bit(v)                                      *)
(*   result = mask (bit v set iff v is a mode)                             *)
(*                                                                         *)
(* Each array entry is a scalar constant (the cfg parser rejects sequence  *)
(* literals). The array is given sorted ascending (the median decoy       *)
(* reads its upper middle element A3).                                     *)
(*                                                                         *)
(* Decoy = TRUE is mode_median_decoy (return the middle element):          *)
(* FinalCorrect then checks that the median's bit is set in the mode       *)
(* mask. With <<1, 1, 2, 3>> the median is 2, the mode is {1}: TLC should  *)
(* report a violation (Mode_decoy.cfg).                                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS A1, A2, A3, A4, Decoy

Aval(j) == CASE j = 0 -> A1 [] j = 1 -> A2 [] j = 2 -> A3 [] j = 3 -> A4 [] OTHER -> 0

Cnt(v) == Cardinality({j \in 0..3 : Aval(j) = v})

Bit(v) == CASE v = 0 -> 1 [] v = 1 -> 2 [] v = 2 -> 4 [] v = 3 -> 8 [] OTHER -> 0

Max4(a, b, c, d) == IF a >= b /\ a >= c /\ a >= d THEN a
                     ELSE IF b >= c /\ b >= d THEN b
                     ELSE IF c >= d THEN c ELSE d

Top0 == Max4(Cnt(0), Cnt(1), Cnt(2), Cnt(3))

OracleMask ==
    (IF Cnt(0) = Top0 THEN 1 ELSE 0) + (IF Cnt(1) = Top0 THEN 2 ELSE 0)
    + (IF Cnt(2) = Top0 THEN 4 ELSE 0) + (IF Cnt(3) = Top0 THEN 8 ELSE 0)

BitSet(m, b) == (m \div b) % 2 = 1

MedianBit == 2 ^ A3

VARIABLES v, top, mask, result, pc
vars == <<v, top, mask, result, pc>>

Init ==
    /\ v = 0
    /\ top = 0
    /\ mask = 0
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF v >= 4
       THEN /\ pc' = "done"
            /\ result' = mask
            /\ UNCHANGED <<v, top, mask>>
       ELSE LET c == Cnt(v)
            IN /\ IF c > top
                  THEN /\ top' = c
                       /\ mask' = Bit(v)
                  ELSE IF c = top
                       THEN /\ top' = top
                            /\ mask' = mask + Bit(v)
                       ELSE /\ top' = top
                            /\ mask' = mask
            /\ v' = v + 1
            /\ UNCHANGED <<result, pc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ v \in 0..4
    /\ top \in 0..4
    /\ mask \in 0..15
    /\ result \in 0..15
    /\ pc \in {"run", "done"}

\* Same mask as the oracle; under Decoy the median's bit must be a mode bit.
FinalCorrect ==
    pc = "done" =>
        IF Decoy
        THEN BitSet(mask, MedianBit)
        ELSE result = OracleMask

\* The candidate counter never passes the value domain.
Bounded == v <= 4

Terminates == <>(pc = "done")
=============================================================================
