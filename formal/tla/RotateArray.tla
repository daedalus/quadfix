----------------------------- MODULE RotateArray ------------------------------
(***************************************************************************)
(* rotate_three_reverses from library.toml as a state machine, checked     *)
(* against the `rotate_array` specification on every non-empty list of     *)
(* length <= MaxLen over Vals and every k in -MaxK..MaxK (the empty list   *)
(* returns [] before the modulo).                                          *)
(*                                                                         *)
(*   k %= n                                                                *)
(*   whole = a[::-1]                                                       *)
(*   return whole[:k][::-1] + whole[k:][::-1]                              *)
(*                                                                         *)
(* One step per reverse. Slices follow Python: a cut c >= 0 is min(c, n),  *)
(* a negative cut c is max(0, n + c).                                      *)
(*                                                                         *)
(* Decoy = FALSE is rotate_three_reverses. Decoy = TRUE is                 *)
(* rotate_no_modulo_decoy: k is not reduced (RotateArray_decoy.cfg). The   *)
(* swapped-cut decoy is checked in Python.                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, MaxK, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 1..MaxLen }

Rev(w) == [j \in 1..Len(w) |-> w[Len(w) + 1 - j]]
Min2(x, y) == IF x < y THEN x ELSE y
Max2(x, y) == IF x > y THEN x ELSE y

\* Python's x % n for any integer x (shifted so the TLA+ % sees a natural)
PyMod(x, n) == (x + n * (MaxK + 1)) % n

\* oracle_rotate_array: position i takes the entry k places before it
Oracle(a, k) == [j \in 1..Len(a) |-> a[PyMod(j - 1 - k, Len(a)) + 1]]

Cut(n, c) == IF c >= 0 THEN Min2(c, n) ELSE Max2(0, n + c)

VARIABLES a, k, w, pc
vars == <<a, k, w, pc>>

Init ==
    /\ a \in Inputs
    /\ k \in -MaxK..MaxK
    /\ w = a
    /\ pc = "whole"

\* the cut index after the modulo (or the raw k for the decoy)
C == Cut(Len(a), IF Decoy THEN k ELSE PyMod(k, Len(a)))

Whole ==
    /\ pc = "whole"
    /\ w' = Rev(a)
    /\ pc' = "parts"
    /\ UNCHANGED <<a, k>>

Parts ==
    /\ pc = "parts"
    /\ w' = Rev(SubSeq(w, 1, C)) \o Rev(SubSeq(w, C + 1, Len(w)))
    /\ pc' = "end"
    /\ UNCHANGED <<a, k>>

Done == pc = "end" /\ UNCHANGED vars

Next == Whole \/ Parts \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Whole \/ Parts)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ k \in -MaxK..MaxK
    /\ pc \in {"whole", "parts", "end"}

AfterWhole == pc = "parts" => w = Rev(a)

\* the result keeps the entries of a, only in another order
Permutes == pc = "end" => Len(w) = Len(a)

FinalCorrect == pc = "end" => w = Oracle(a, k)

Terminates == <>(pc = "end")
=============================================================================
