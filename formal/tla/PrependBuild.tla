------------------------------ MODULE PrependBuild ---------------------------
(***************************************************************************)
(* prepend_append_reverse from library.toml as a state machine, checked    *)
(* against the `prepend_build` specification on every list of at most      *)
(* MaxLen pieces, each a string of at most 2 characters over {1, 2}.       *)
(*                                                                         *)
(*   parts = []                                                            *)
(*   for c in pieces: parts.append(c)                                      *)
(*   parts.reverse()                                                       *)
(*   return "".join(parts)                                                 *)
(*                                                                         *)
(* A string is a sequence of characters; join is concatenation.            *)
(*                                                                         *)
(* Forward = FALSE is prepend_append_reverse.                              *)
(* Forward = TRUE  is prepend_forward_decoy: no reverse, so the pieces     *)
(* come out first to last (PrependBuild_decoy.cfg). The reversed-text      *)
(* decoy is checked in Python.                                             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Forward

Chars == 1..2
Pieces == UNION { [1..n -> Chars] : n \in 0..2 }
Inputs == UNION { [1..n -> Pieces] : n \in 0..MaxLen }

RECURSIVE Join(_)
Join(ps) == IF Len(ps) = 0 THEN <<>> ELSE Head(ps) \o Join(Tail(ps))

Rev(sq) == [j \in 1..Len(sq) |-> sq[Len(sq) + 1 - j]]

\* oracle_prepend_build: x_n + ... + x_1, the last piece first.
RECURSIVE Oracle(_)
Oracle(a) == IF Len(a) = 0 THEN <<>> ELSE a[Len(a)] \o Oracle(SubSeq(a, 1, Len(a) - 1))

VARIABLES a, i, parts, result, done
vars == <<a, i, parts, result, done>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ parts = << >>
    /\ result = << >>
    /\ done = FALSE

\* One loop iteration: append the piece.
Step ==
    /\ i <= Len(a)
    /\ parts' = Append(parts, a[i])
    /\ i' = i + 1
    /\ UNCHANGED <<a, result, done>>

\* After the loop: reverse once, join once.
Finish ==
    /\ i > Len(a)
    /\ ~done
    /\ result' = Join(IF Forward THEN parts ELSE Rev(parts))
    /\ done' = TRUE
    /\ UNCHANGED <<a, i, parts>>

Idle == done /\ UNCHANGED vars

Next == Step \/ Finish \/ Idle
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ done \in BOOLEAN

\* parts holds the pieces scanned so far, in order.
PartsArePrefix == parts = SubSeq(a, 1, i - 1)

FinalCorrect == done => result = Oracle(a)

Terminates == <>done
=============================================================================
