--------------------------- MODULE ProductExceptSelf --------------------------
(***************************************************************************)
(* product_prefix_suffix from library.toml (int path) as a state machine,  *)
(* checked against the `product_except_self` specification on every input  *)
(* of length <= MaxLen over Vals.                                          *)
(*                                                                         *)
(*   out = [1] * n;  run = 1                                               *)
(*   for i in range(n):          out[i] = run;   run *= a[i]               *)
(*   run = 1                                                               *)
(*   for i in range(n-1, -1, -1): out[i] *= run; run *= a[i]              *)
(*                                                                         *)
(* Decoy = FALSE is product_prefix_suffix. Decoy = TRUE is                 *)
(* product_prefix_only_decoy: the suffix pass is missing                   *)
(* (ProductExceptSelf_decoy.cfg). The division decoy raises ZeroDivision   *)
(* and is checked in Python.                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Decoy

Vals == -1..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Prod(_)
Prod(w) == IF w = <<>> THEN 1 ELSE Head(w) * Prod(Tail(w))

\* oracle_product_except_self
Oracle(a, j) == Prod(SubSeq(a, 1, j - 1) \o SubSeq(a, j + 1, Len(a)))

VARIABLES a, out, run, i, pc
vars == <<a, out, run, i, pc>>

Init ==
    /\ a \in Inputs
    /\ out = [j \in 1..Len(a) |-> 1]
    /\ run = 1
    /\ i = 1
    /\ pc = "prefix"

Prefix ==
    /\ pc = "prefix"
    /\ IF i <= Len(a)
       THEN /\ out' = [out EXCEPT ![i] = run]
            /\ run' = run * a[i]
            /\ i' = i + 1
            /\ pc' = "prefix"
       ELSE /\ run' = 1
            /\ i' = Len(a)
            /\ pc' = IF Decoy THEN "end" ELSE "suffix"
            /\ UNCHANGED out
    /\ UNCHANGED a

Suffix ==
    /\ pc = "suffix"
    /\ IF i >= 1
       THEN /\ out' = [out EXCEPT ![i] = @ * run]
            /\ run' = run * a[i]
            /\ i' = i - 1
            /\ pc' = "suffix"
       ELSE /\ pc' = "end"
            /\ UNCHANGED <<out, run, i>>
    /\ UNCHANGED a

Done == pc = "end" /\ UNCHANGED vars

Next == Prefix \/ Suffix \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Prefix \/ Suffix)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ pc \in {"prefix", "suffix", "end"}

PrefixInv == pc = "prefix" =>
    /\ run = Prod(SubSeq(a, 1, i - 1))
    /\ \A j \in 1..(i - 1) : out[j] = Prod(SubSeq(a, 1, j - 1))

\* the suffix pass finishes entries from the right: j > i holds the answer
SuffixInv == pc = "suffix" =>
    /\ run = Prod(SubSeq(a, i + 1, Len(a)))
    /\ \A j \in (i + 1)..Len(a) : out[j] = Oracle(a, j)
    /\ \A j \in 1..i : out[j] = Prod(SubSeq(a, 1, j - 1))

FinalCorrect == pc = "end" => \A j \in 1..Len(a) : out[j] = Oracle(a, j)

Terminates == <>(pc = "end")
=============================================================================
