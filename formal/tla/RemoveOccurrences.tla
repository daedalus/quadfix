---------------------------- MODULE RemoveOccurrences ----------------------------
(***************************************************************************)
(* remove_occurrences_scan from library.toml as a state machine, checked    *)
(* against the `remove_occurrences` specification (oracle_remove_occurrences) *)
(* on every list a of length <= MaxLenA and b of length <= MaxLenB over Vals. *)
(*                                                                         *)
(*   out = list(a)                                                       *)
(*   for x in b:                                                         *)
(*       for i, y in enumerate(out):                                     *)
(*           if y == x: out.pop(i); break                                *)
(*   return out                                                          *)
(*                                                                         *)
(* One step handles one item of b: if it occurs in out, the first copy    *)
(* (leftmost in out) is removed. The oracle applies the same one-copy      *)
(* removal recursively over b.                                           *)
(*                                                                         *)
(* RemoveAll = TRUE is remove_occurrences_set_decoy: every copy of x is    *)
(* dropped at once, so a = <<1, 1>>, b = <<1>> gives <<>> instead of       *)
(* <<1>> (RemoveOccurrences_decoy.cfg). TLC should report a violation.     *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLenA, MaxLenB, RemoveAll

Seqs(n) == UNION { [1..m -> Vals] : m \in 0..n }

\* first position of x in s, or 0 when absent
FirstPos(s, x) ==
    IF \E p \in 1..Len(s) : s[p] = x
    THEN CHOOSE p \in 1..Len(s) : s[p] = x /\ \A q \in 1..(p - 1) : s[q] # x
    ELSE 0

Del(s, p) == SubSeq(s, 1, p - 1) \o SubSeq(s, p + 1, Len(s))

\* oracle_remove_occurrences: one copy of x removed from out, if present
RECURSIVE RemoveOne(_, _)
RemoveOne(out, x) ==
    LET p == FirstPos(out, x)
    IN IF p = 0 THEN out ELSE Del(out, p)

\* one copy per item of b, in b's order
RECURSIVE Oracle(_, _)
Oracle(a, b) ==
    IF Len(b) = 0 THEN a ELSE Oracle(RemoveOne(a, b[1]), Tail(b))

VARIABLES a, b, bi, out, pc
vars == <<a, b, bi, out, pc>>

Init ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ bi = 1
    /\ out = a
    /\ pc = "loop"

\* the scan for one requested item
Step ==
    /\ pc = "loop"
    /\ IF bi > Len(b)
       THEN /\ pc' = "done"
            /\ UNCHANGED <<bi, out>>
       ELSE /\ LET x == b[bi]
              IN /\ out' = IF RemoveAll
                            THEN SelectSeq(out, LAMBDA y : y # x)
                            ELSE RemoveOne(out, x)
                 /\ bi' = bi + 1
                 /\ pc' = "loop"
    /\ UNCHANGED <<a, b>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Seqs(MaxLenA)
    /\ b \in Seqs(MaxLenB)
    /\ bi \in 1..(MaxLenB + 1)
    /\ out \in Seqs(MaxLenA)
    /\ pc \in {"loop", "done"}

\* removing never adds items: out stays within a's length
Bounded == Len(out) <= Len(a)

\* each step consumes exactly one item of b
Progress == out = Oracle(a, SubSeq(b, 1, bi - 1))

FinalCorrect == pc = "done" => out = Oracle(a, b)

Terminates == <>(pc = "done")
=============================================================================
