---------------------------- MODULE MoveZeroes -----------------------------
(***************************************************************************)
(* move_two_pointer from library.toml (exact int path) as a state machine, *)
(* checked against the `move_zeroes` specification on every list of        *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   write = 0                                                             *)
(*   for read in range(n):                                                 *)
(*       if out[read] != 0: swap out[write], out[read]; write += 1         *)
(*                                                                         *)
(* Decoy = TRUE is move_swap_end_decoy: a zero at `left` is swapped with   *)
(* `right`, and right moves in (MoveZeroes_decoy.cfg). The skip decoy is   *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_move_zeroes: items that are not 0 in order, then the zeros
Oracle(a) == SelectSeq(a, LAMBDA x : x # 0) \o SelectSeq(a, LAMBDA x : x = 0)

Swap(s, p, q) == [s EXCEPT ![p] = s[q], ![q] = s[p]]

\* w is the write pointer (or left); r is the read pointer (or right)
VARIABLES a, out, w, r, fin
vars == <<a, out, w, r, fin>>

Init ==
    /\ a \in Inputs
    /\ out = a
    /\ w = 1
    /\ r = IF Decoy THEN Len(a) ELSE 1
    /\ fin = FALSE

StepGood ==
    /\ ~Decoy /\ ~fin /\ r <= Len(a)
    /\ IF out[r] # 0 THEN out' = Swap(out, w, r) /\ w' = w + 1 ELSE UNCHANGED <<out, w>>
    /\ r' = r + 1
    /\ UNCHANGED <<a, fin>>

StepDecoy ==
    /\ Decoy /\ ~fin /\ w < r
    /\ IF out[w] = 0
       THEN out' = Swap(out, w, r) /\ r' = r - 1 /\ UNCHANGED w
       ELSE w' = w + 1 /\ UNCHANGED <<out, r>>
    /\ UNCHANGED <<a, fin>>

Finish ==
    /\ ~fin
    /\ IF Decoy THEN w >= r ELSE r > Len(a)
    /\ fin' = TRUE
    /\ UNCHANGED <<a, out, w, r>>

Done == fin /\ UNCHANGED vars

Next == StepGood \/ StepDecoy \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(StepGood \/ StepDecoy \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ out \in Inputs /\ Len(out) = Len(a) /\ fin \in BOOLEAN

\* the prefix before w is the nonzero items read so far, in order; zeros sit between w and r
PrefixIsNonzero == ~Decoy =>
    SubSeq(out, 1, w - 1) = SelectSeq(SubSeq(a, 1, r - 1), LAMBDA x : x # 0)

FinalCorrect == fin => out = Oracle(a)

Terminates == <>fin
=============================================================================
