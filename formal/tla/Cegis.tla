-------------------------------- MODULE Cegis --------------------------------
(***************************************************************************)
(* The CEGIS loop of acl.py (function `cegis`), abstracted over what       *)
(* candidates and inputs are.                                              *)
(*                                                                         *)
(*   for each candidate c (in some order):                                 *)
(*       if c disagrees with a known counterexample: prune it              *)
(*       else run the verifier over all inputs:                            *)
(*           no failing input  -> c is a solution                          *)
(*           a failing input x -> remember x as a counterexample           *)
(*                                                                         *)
(* `pass` (does candidate c give the oracle's output on input x?) is       *)
(* chosen in Init from every possible table, so TLC checks the loop for    *)
(* every possible candidate space of this size at once. The candidate      *)
(* order and the verifier's choice of failing input are left              *)
(* nondeterministic, which covers acl.py's fixed choices.                  *)
(*                                                                         *)
(* What is checked:                                                        *)
(*  - soundness:    every accepted candidate passes every input;           *)
(*  - completeness: the counterexample cache never prunes a correct        *)
(*                  candidate, so the loop finds every correct filling     *)
(*                  (and "no solution" is a real negative result);         *)
(*  - cost:         verifier calls = solutions + counterexamples, so the   *)
(*                  verifier runs at most |correct| + |Inputs| times,      *)
(*                  however many candidates the sketch has;                *)
(*  - termination.                                                         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Cands, Inputs, PruneCorrect

VARIABLES pass, untried, cexs, solutions, calls
vars == <<pass, untried, cexs, solutions, calls>>

Correct(c) == \A x \in Inputs : pass[c, x]
CorrectSet == { c \in Cands : Correct(c) }

Init ==
    /\ pass \in [Cands \X Inputs -> BOOLEAN]
    /\ untried = Cands
    /\ cexs = {}
    /\ solutions = {}
    /\ calls = 0

\* PruneCorrect = TRUE is the decoy: prune on any known counterexample
\* without checking that it actually refutes this candidate.
CacheRefutes(c) ==
    IF PruneCorrect THEN cexs /= {} ELSE ~(\A x \in cexs : pass[c, x])

Try(c) ==
    /\ untried' = untried \ {c}
    /\ IF ~CacheRefutes(c)
       THEN \* survives the cache: call the verifier
            /\ calls' = calls + 1
            /\ IF Correct(c)
               THEN /\ solutions' = solutions \cup {c}
                    /\ UNCHANGED cexs
               ELSE /\ \E x \in Inputs : ~pass[c, x] /\ cexs' = cexs \cup {x}
                    /\ UNCHANGED solutions
       ELSE \* pruned by a known counterexample, no verifier call
            UNCHANGED <<cexs, solutions, calls>>
    /\ UNCHANGED pass

Finished == untried = {} /\ UNCHANGED vars

Next == (\E c \in untried : Try(c)) \/ Finished
Spec == Init /\ [][Next]_vars /\ WF_vars(\E c \in untried : Try(c))

-----------------------------------------------------------------------------
TypeOK ==
    /\ untried \subseteq Cands
    /\ cexs \subseteq Inputs
    /\ solutions \subseteq Cands
    /\ calls \in 0..Cardinality(Cands)

Sound == solutions \subseteq CorrectSet

\* Correct candidates are never pruned: each one already tried is a solution.
NoCorrectPruned == \A c \in CorrectSet \ untried : c \in solutions

Complete == untried = {} => solutions = CorrectSet

\* Every counterexample refutes some candidate that was tried.
CexsInformative == \A x \in cexs : \E c \in Cands \ untried : ~pass[c, x]

\* Each verifier call yields a solution or a NEW counterexample (the candidate
\* passed every known one), so the verifier runs at most
\* |CorrectSet| + |Inputs| times.
CallBound ==
    /\ calls = Cardinality(solutions) + Cardinality(cexs)
    /\ calls <= Cardinality(CorrectSet) + Cardinality(Inputs)

Terminates == <>(untried = {})
=============================================================================
