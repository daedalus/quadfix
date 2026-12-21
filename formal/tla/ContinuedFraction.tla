-------------------------- MODULE ContinuedFraction ---------------------------
(***************************************************************************)
(* cf_append from library.toml as the Euclidean walk, checked against the  *)
(* continued_fraction specification (the recursive oracle below) for every *)
(* x0 in 0..MaxVal and y0 in 1..MaxVal.                                     *)
(*                                                                         *)
(*   out = <<>>; x = x0; y = y0                                             *)
(*   while y > 0:                                                          *)
(*       q = x \div y; r = x % y                                            *)
(*       out.append(q); x = y; y = r                                       *)
(*                                                                         *)
(* DropLast = 1 is cf_drop_last_decoy: the final quotient is never         *)
(* appended. TLC should report a violation (ContinuedFraction_decoy.cfg):  *)
(* x0 = 3, y0 = 1 gives <<>>, not <<3>>.                                    *)
(* Negative arguments are outside the model (TLA's \div and % are the      *)
(* positive ones); the Python tests cover them.                            *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxVal, DropLast

RECURSIVE CF(_, _)
CF(m, n) == IF n = 0 THEN <<>> ELSE <<m \div n>> \o CF(n, m % n)

VARIABLES x0, y0, x, y, out, pc
vars == <<x0, y0, x, y, out, pc>>

Init ==
    /\ x0 \in 0..MaxVal
    /\ y0 \in 1..MaxVal
    /\ x = x0
    /\ y = y0
    /\ out = <<>>
    /\ pc = "step"

\* one Euclidean step: append the quotient, carry the remainder
Step ==
    /\ pc = "step"
    /\ LET q == x \div y
           r == x % y
       IN /\ out' = IF DropLast = 1 /\ r = 0 THEN out ELSE Append(out, q)
          /\ x' = y
          /\ y' = r
          /\ pc' = IF r = 0 THEN "done" ELSE "step"
    /\ UNCHANGED <<x0, y0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ x0 \in 0..MaxVal
    /\ y0 \in 1..MaxVal
    /\ x \in 0..MaxVal
    /\ y \in 0..MaxVal
    /\ out \in UNION {[1..k -> 0..MaxVal] : k \in 0..(MaxVal + 1)}
    /\ pc \in {"step", "done"}

\* the quotients written so far followed by the rest of the expansion are
\* exactly the expansion of the input: the invariant that makes appending right
PrefixCorrect == out \o CF(x, y) = CF(x0, y0)

FinalCorrect == pc = "done" => out = CF(x0, y0)

Terminates == <>(pc = "done")
===============================================================================
