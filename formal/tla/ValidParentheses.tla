------------------------- MODULE ValidParentheses --------------------------
(***************************************************************************)
(* paren_stack from library.toml as a state machine, checked against the   *)
(* `valid_parentheses` specification on every string of length <= MaxLen.  *)
(* Brackets are numbers: 1..3 open, and the closer of k is k + 3.          *)
(*                                                                         *)
(*   for c in s:                                                           *)
(*       if c is a closer:                                                 *)
(*           if not stack or stack.pop() != opener(c): return False        *)
(*       else: stack.append(c)                                             *)
(*   return not stack                                                      *)
(*                                                                         *)
(* Decoy = TRUE is paren_no_final_decoy: the final emptiness test is       *)
(* missing (ValidParentheses_decoy.cfg). The count decoy is a Python check.*)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Syms == 1..6

Inputs == UNION { [1..n -> Syms] : n \in 0..MaxLen }

\* oracle_valid_parentheses: delete adjacent matched pairs until nothing is left
RECURSIVE Valid(_)
Valid(s) == IF s = <<>> THEN TRUE
    ELSE \E k \in 1..(Len(s) - 1) :
            /\ s[k] \in 1..3 /\ s[k + 1] = s[k] + 3
            /\ Valid(SubSeq(s, 1, k - 1) \o SubSeq(s, k + 2, Len(s)))

VARIABLES a, i, stack, fin, res
vars == <<a, i, stack, fin, res>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ stack = <<>>
    /\ fin = FALSE
    /\ res = FALSE

Step ==
    /\ ~fin
    /\ i <= Len(a)
    /\ IF a[i] > 3
       THEN IF stack = <<>> \/ Head(stack) # a[i] - 3
            THEN fin' = TRUE /\ res' = FALSE /\ UNCHANGED <<i, stack>>
            ELSE stack' = Tail(stack) /\ i' = i + 1 /\ UNCHANGED <<fin, res>>
       ELSE stack' = <<a[i]>> \o stack /\ i' = i + 1 /\ UNCHANGED <<fin, res>>
    /\ UNCHANGED a

Finish ==
    /\ ~fin
    /\ i > Len(a)
    /\ fin' = TRUE
    /\ res' = IF Decoy THEN TRUE ELSE stack = <<>>
    /\ UNCHANGED <<a, i, stack>>

Done == fin /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ i \in 1..(MaxLen + 1) /\ fin \in BOOLEAN /\ res \in BOOLEAN

\* every stack item is an opener, and the prefix read so far is valid once the stack is peeled
OnlyOpeners == \A p \in 1..Len(stack) : stack[p] \in 1..3

\* a False answer is a real mismatch: the prefix cannot be completed into a valid string
FalseIsInvalid == (fin /\ ~res /\ ~Decoy) => ~Valid(a)

FinalCorrect == fin => res = Valid(a)

Terminates == <>fin
=============================================================================
