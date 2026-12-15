----------------------------- MODULE Prover ---------------------------------
(***************************************************************************)
(* proof.py's path exploration (`_PathContext.branch` / `_explore`) as a    *)
(* state machine, abstracted over what the program branches on and what the *)
(* solver answers.                                                         *)
(*                                                                         *)
(* An input x takes `take[x, k]` at decision k, and `differ[x]` says the    *)
(* two functions really behave differently on x. The solver is honest: it   *)
(* answers unsat only for a side no input can reach, and unsat for the      *)
(* final "do the behaviours differ" check only when no followed input       *)
(* differs. Its other answers are free (sat is allowed for an unreachable   *)
(* side, unknown for a reachable one), which is exactly the freedom the    *)
(* real Z3 has. Each transition below is one answer.                        *)
(*                                                                         *)
(* What is checked (`Sound`): a proof means no input differs.              *)
(*   - PruneUnknown = TRUE is the old pruning bug: a side the solver       *)
(*     answered unknown for counted as infeasible and was dropped;         *)
(*   - TrustFinalUnknown = TRUE is the other: unknown at the final check   *)
(*     counted as "no difference".                                          *)
(* Both reach "proved" for a pair that differs on some input.              *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Inputs, MaxDepth, PruneUnknown, TrustFinalUnknown

Paths == UNION {[1..k -> BOOLEAN] : k \in 0..MaxDepth}

Follows(take, x, p) == \A k \in 1..Len(p) : take[x, k] = p[k]
Feasible(take, p) == \E x \in Inputs : Follows(take, x, p)
Differs(take, differ, p) == \E x \in Inputs : Follows(take, x, p) /\ differ[x]

VARIABLES take, differ, cur, todo, leaves, status
vars == <<take, differ, cur, todo, leaves, status>>

Init ==
    /\ take \in [Inputs \X (1..MaxDepth) -> BOOLEAN]
    /\ differ \in [Inputs -> BOOLEAN]
    /\ cur = <<>>
    /\ todo = {}
    /\ leaves = {}
    /\ status = "running"

\* One branch decision at `cur`. Taking TRUE is always possible (the solver
\* may say sat for anything). Taking FALSE means TRUE was answered unsat, so
\* in the fixed version no input may reach TRUE. The FALSE side is queued when
\* it may be feasible: always in the fixed version, only if the solver said so
\* in the decoy. Not queueing it means unsat, which the fixed version allows
\* only when it really is unreachable.
Decide ==
    /\ status = "running"
    /\ Len(cur) < MaxDepth
    /\ UNCHANGED <<take, differ, leaves>>
    /\ status' = "running"
    /\ \/ \* the solver could not rule out the FALSE side: take TRUE, queue it
          /\ cur' = cur \o <<TRUE>>
          /\ todo' = todo \cup {cur \o <<FALSE>>}
       \/ \* the FALSE side was answered unsat (or, decoy, unknown): take TRUE
          /\ (PruneUnknown \/ ~Feasible(take, cur \o <<FALSE>>))
          /\ cur' = cur \o <<TRUE>>
          /\ todo' = todo
       \/ \* the TRUE side was answered unsat (or, decoy, unknown): take FALSE
          /\ (PruneUnknown \/ ~Feasible(take, cur \o <<TRUE>>))
          /\ cur' = cur \o <<FALSE>>
          /\ todo' = todo

\* A full path: the behaviour check. A real difference may be reported as a
\* counterexample (sat) or, when the fixed version cannot decide (unknown),
\* stops the proof. The decoy counts unknown as no difference and goes on.
Finish ==
    /\ status = "running"
    /\ Len(cur) = MaxDepth
    /\ UNCHANGED <<take, differ>>
    /\ leaves' = leaves \cup {cur}
    /\ IF Differs(take, differ, cur)
       THEN \/ /\ status' = "counterexample"
               /\ UNCHANGED <<cur, todo>>
            \/ /\ ~TrustFinalUnknown /\ status' = "unsupported"
               /\ UNCHANGED <<cur, todo>>
            \/ /\ TrustFinalUnknown /\ \* unknown: no difference, keep going
                  IF todo = {}
                  THEN /\ status' = "proved"
                       /\ UNCHANGED <<cur, todo>>
                  ELSE /\ cur' = CHOOSE q \in todo : TRUE
                       /\ todo' = todo \ {cur'}
                       /\ status' = "running"
       ELSE IF todo = {}
            THEN /\ status' = "proved"
                 /\ UNCHANGED <<cur, todo>>
            ELSE /\ cur' = CHOOSE q \in todo : TRUE
                 /\ todo' = todo \ {cur'}
                 /\ status' = "running"

Terminal == status /= "running" /\ UNCHANGED vars

Next == Decide \/ Finish \/ Terminal
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
TypeOK ==
    /\ cur \in Paths
    /\ todo \subseteq Paths
    /\ leaves \subseteq Paths
    /\ status \in {"running", "proved", "counterexample", "unsupported"}

\* The point of the model: a proof covers every input that could differ.
Sound == status = "proved" => \A x \in Inputs : ~differ[x]

Terminates == <>(status /= "running")
=============================================================================
