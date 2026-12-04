------------------------------- MODULE Drain --------------------------------
(***************************************************************************)
(* drain_iter from library.py as a state machine, checked against the      *)
(* `drain` specification (oracle_drain) on every queue of length <= MaxLen *)
(* over Vals.                                                              *)
(*                                                                         *)
(*   total = 0                                                             *)
(*   for x in queue: total += x                                            *)
(*   queue.clear()                                                         *)
(*   return total                                                          *)
(*                                                                         *)
(* Float addition is not associative, so the order of the fold is the      *)
(* specification. TLA+ integers are exact, so `+` is modelled by the       *)
(* order-sensitive Op(acc, x) = 2 * acc + x: any reordering shows up.      *)
(*                                                                         *)
(* Lifo = TRUE is drain_pop_decoy (queue.pop() from the back). TLC should  *)
(* report a violation (Drain_decoy.cfg).                                   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Lifo

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Op(acc, x) == 2 * acc + x

\* oracle_drain: reduce(Op, a, 0), front to back.
RECURSIVE Fold(_, _)
Fold(acc, s) == IF s = << >> THEN acc ELSE Fold(Op(acc, Head(s)), Tail(s))
Oracle(a) == Fold(0, a)

VARIABLES a, queue, i, total, pc
vars == <<a, queue, i, total, pc>>

Init ==
    /\ a \in Inputs
    /\ queue = a
    /\ i = 1
    /\ total = 0
    /\ pc = IF Lifo THEN "pop" ELSE "iter"

\* for x in queue: total += x
Iter ==
    /\ pc = "iter"
    /\ IF i > Len(queue)
       THEN pc' = "clear" /\ UNCHANGED <<i, total>>
       ELSE total' = Op(total, queue[i]) /\ i' = i + 1 /\ UNCHANGED pc
    /\ UNCHANGED <<a, queue>>

\* queue.clear()
Clear ==
    /\ pc = "clear"
    /\ queue' = << >>
    /\ pc' = "done"
    /\ UNCHANGED <<a, i, total>>

\* The decoy: while queue: total += queue.pop()
Pop ==
    /\ pc = "pop"
    /\ IF queue = << >>
       THEN pc' = "done" /\ UNCHANGED <<queue, total>>
       ELSE /\ total' = Op(total, queue[Len(queue)])
            /\ queue' = SubSeq(queue, 1, Len(queue) - 1)
            /\ UNCHANGED pc
    /\ UNCHANGED <<a, i>>

Done == pc = "done" /\ UNCHANGED vars

Next == Iter \/ Clear \/ Pop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Iter \/ Clear \/ Pop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ total \in Int
    /\ pc \in {"iter", "clear", "pop", "done"}

\* The running total is the fold of the consumed prefix.
PrefixCorrect == pc = "iter" => total = Fold(0, SubSeq(a, 1, i - 1))

\* Same result as the original, and the queue is left empty as pop(0) leaves it.
FinalCorrect == pc = "done" => total = Oracle(a) /\ queue = << >>

\* One step per element.
Bounded == i <= Len(a) + 1

Terminates == <>(pc = "done")
=============================================================================
