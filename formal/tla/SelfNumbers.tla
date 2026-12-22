------------------------------ MODULE SelfNumbers ------------------------------
(***************************************************************************)
(* self_sieve from library.toml as a state machine, checked against the     *)
(* `self_numbers` specification on 1..w for every w <= MaxN. `marked` is    *)
(* the set of numbers generated so far (j + digit sum(j)).                  *)
(*                                                                          *)
(*   marked = {}                                                           *)
(*   for j in 1..w:                                                         *)
(*       if j + digitsum(j) <= w: marked.add(j + digitsum(j))               *)
(*   return [k for k in 1..w if k not in marked]                            *)
(*                                                                          *)
(* The output is the set; the Python list is that set in increasing order.  *)
(* LastDigit = TRUE adds only the last digit (self_lastdigit_decoy):        *)
(* w = 11 keeps 11, not 10 + 1 (SelfNumbers_decoy.cfg).                     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, LastDigit

Inputs == 0..MaxN

RECURSIVE DigitSum(_)
DigitSum(k) == IF k = 0 THEN 0 ELSE (k % 10) + DigitSum(k \div 10)

DSum(k) == IF LastDigit THEN k % 10 ELSE DigitSum(k)

VARIABLES w, j, marked, out, pc
vars == <<w, j, marked, out, pc>>

Init ==
    /\ w \in Inputs
    /\ j = 1
    /\ marked = {}
    /\ out = {}
    /\ pc = "mark"

Mark ==
    /\ pc = "mark" /\ j <= w
    /\ LET g == j + DSum(j)
       IN marked' = IF g <= w THEN marked \cup {g} ELSE marked
    /\ j' = j + 1
    /\ UNCHANGED <<w, out, pc>>

Finish ==
    /\ pc = "mark" /\ j > w
    /\ out' = {k \in 1..w : k \notin marked}
    /\ pc' = "done"
    /\ UNCHANGED <<w, j, marked>>

Done == pc = "done" /\ UNCHANGED vars

Next == Mark \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Mark \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ w \in Inputs
    /\ j \in 1..w + 1
    /\ marked \subseteq 1..MaxN
    /\ out \subseteq 1..MaxN
    /\ pc \in {"mark", "done"}

\* marked holds exactly the generated numbers of the generators processed
MarkedCorrect == marked = {g \in 1..w : \E i \in 1..j - 1 : i + DSum(i) = g}

\* the definitional answer, with the true digit sum
Oracle == {k \in 1..w : \A i \in 1..k - 1 : i + DigitSum(i) # k}

FinalCorrect == pc = "done" => out = Oracle

Terminates == <>(pc = "done")
================================================================================
