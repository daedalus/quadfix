------------------------- MODULE SearchSortedMatrix -------------------------
(***************************************************************************)
(* search_sorted_matrix_staircase from library.toml as a state machine,    *)
(* checked against the `search_sorted_matrix` specification                *)
(* (oracle_search_sorted_matrix) on the fixed 2x2 matrix                   *)
(* <<A1, A2, A3, A4>> (row-major), whose rows and columns are sorted.      *)
(*                                                                         *)
(*   r = 0; c = 1                                    (top-right corner)    *)
(*   while r <= 1 and c >= 0:                                              *)
(*       if mat[r][c] = T: found at (r, c); done                           *)
(*       elif mat[r][c] < T: r = r + 1                                     *)
(*       else: c = c - 1                                                   *)
(*   not found                                                             *)
(*                                                                         *)
(* Each entry is a scalar constant (the cfg parser rejects sequence        *)
(* literals); entries are distinct in the cfgs, so the position is unique. *)
(*                                                                         *)
(* Decoy = TRUE is search_sorted_matrix_flat_decoy (bisect over the        *)
(* flattened matrix, which is not sorted): FinalCorrect then checks the   *)
(* flattened-bisect position against the oracle. With <<1, 3, 2, 4>> and   *)
(* T = 2 the bisect lands on index 1 (value 3) and misses: TLC should      *)
(* report a violation (SearchSortedMatrix_decoy.cfg).                      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS A1, A2, A3, A4, T, Decoy

Aval(r, c) == CASE r = 0 /\ c = 0 -> A1 [] r = 0 /\ c = 1 -> A2
              [] r = 1 /\ c = 0 -> A3 [] r = 1 /\ c = 1 -> A4
              [] OTHER -> 0

Fval(i) == CASE i = 0 -> A1 [] i = 1 -> A2 [] i = 2 -> A3 [] i = 3 -> A4 [] OTHER -> 0

OraclePos ==
    CASE T = A1 -> <<0, 0>> [] T = A2 -> <<0, 1>>
    [] T = A3 -> <<1, 0>> [] T = A4 -> <<1, 1>>
    [] OTHER -> <<-1, -1>>

RECURSIVE BisectIdx(_, _)
BisectIdx(lo, hi) ==
    IF lo >= hi THEN lo
    ELSE LET m == (lo + hi) \div 2
         IN IF Fval(m) < T THEN BisectIdx(m + 1, hi) ELSE BisectIdx(lo, m)

DecoyIdx == BisectIdx(0, 4)

DecoyPos ==
    IF DecoyIdx < 4 /\ Fval(DecoyIdx) = T
    THEN <<DecoyIdx \div 2, DecoyIdx % 2>>
    ELSE <<-1, -1>>

VARIABLES r, c, fr, fc, pc
vars == <<r, c, fr, fc, pc>>

Init ==
    /\ r = 0
    /\ c = 1
    /\ fr = -1
    /\ fc = -1
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF r <= 1 /\ c >= 0
       THEN IF Aval(r, c) = T
            THEN /\ pc' = "done"
                 /\ fr' = r
                 /\ fc' = c
                 /\ UNCHANGED <<r, c>>
            ELSE IF Aval(r, c) < T
                 THEN /\ r' = r + 1
                      /\ UNCHANGED <<c, fr, fc, pc>>
                 ELSE /\ c' = c - 1
                      /\ UNCHANGED <<r, fr, fc, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<r, c, fr, fc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ r \in 0..2
    /\ c \in -1..1
    /\ fr \in -1..1
    /\ fc \in -1..1
    /\ pc \in {"run", "done"}

\* Same position as the oracle; under Decoy the flattened-bisect position.
FinalCorrect ==
    pc = "done" =>
        IF Decoy
        THEN DecoyPos = OraclePos
        ELSE <<fr, fc>> = OraclePos

\* The staircase indices stay within one step of the matrix.
Bounded == r <= 2 /\ c <= 1 /\ c >= -1

Terminates == <>(pc = "done")
=============================================================================
