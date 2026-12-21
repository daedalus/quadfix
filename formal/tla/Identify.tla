----------------------------- MODULE Identify -----------------------------
(***************************************************************************)
(* identify() from analysis.py: which spec does a function compute, when  *)
(* it matches more than one? Replayed over every choice of cases and      *)
(* oracles for the specs, and every probe order.                          *)
(*                                                                        *)
(*   for spec in probe_order:                                             *)
(*       if fn is right on every case of spec:                            *)
(*           return widest(fn, spec)                                      *)
(*                                                                        *)
(*   def widest(fn, spec):                                                *)
(*       while some unseen spec contains `spec` and fn matches it:        *)
(*           spec = that one                                              *)
(*       return spec                                                      *)
(*                                                                        *)
(* wide contains narrow when wide's oracle is right on every case of      *)
(* narrow, e.g. suffix_array contains inverse_permutation. An oracle is a *)
(* function on every input; its spec checks it on `cases` only.           *)
(* The function under test is 0 everywhere: outputs can be renamed per    *)
(* input, so this loses no case.                                          *)
(*                                                                        *)
(* MaxClimbs = 0 returns the first match: Identify_first_decoy.cfg.       *)
(* MaxClimbs = 1 stops one spec up; containment is not transitive on      *)
(* finite cases, so a wider match can remain: Identify_once_decoy.cfg.    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Specs, Inputs, Outputs, MaxClimbs

NONE == 0  \* no spec matched yet; the cfgs keep Specs above it
Fn == [x \in Inputs |-> 0]

VARIABLES oracle, cases, unprobed, answer, seen, done
vars == <<oracle, cases, unprobed, answer, seen, done>>

Matches(s) == \A x \in cases[s] : oracle[s][x] = Fn[x]
Contains(wide, narrow) ==
    /\ wide /= narrow
    /\ \A x \in cases[narrow] : oracle[wide][x] = oracle[narrow][x]

Init ==
    /\ oracle \in [Specs -> [Inputs -> Outputs]]
    /\ cases \in [Specs -> (SUBSET Inputs) \ {{}}]
    \* no cycle, or nothing is widest; test_containment_has_no_cycle checks SPECS
    /\ \A a, b \in Specs : ~(Contains(a, b) /\ Contains(b, a))
    /\ \A a, b, c \in Specs : ~(Contains(a, b) /\ Contains(b, c) /\ Contains(c, a))
    /\ unprobed = Specs
    /\ answer = NONE
    /\ seen = {}
    /\ done = FALSE

\* the probe order is any order: patterns and tree similarity choose it
Probe ==
    /\ ~done
    /\ answer = NONE
    /\ \E s \in unprobed :
        /\ unprobed' = unprobed \ {s}
        /\ answer' = IF Matches(s) THEN s ELSE NONE
        /\ seen' = IF Matches(s) THEN {s} ELSE {}
        /\ done' = (~Matches(s) /\ unprobed = {s})
    /\ UNCHANGED <<oracle, cases>>

Wider == {s \in Specs \ seen : Contains(s, answer) /\ Matches(s)}

Climb ==
    /\ ~done
    /\ answer /= NONE
    /\ IF Wider = {} \/ Cardinality(seen) > MaxClimbs
       THEN done' = TRUE /\ UNCHANGED <<answer, seen>>
       ELSE \E s \in Wider : answer' = s /\ seen' = seen \cup {s} /\ done' = FALSE
    /\ UNCHANGED <<oracle, cases, unprobed>>

Done == done /\ UNCHANGED vars

Next == Probe \/ Climb \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Probe \/ Climb)

-----------------------------------------------------------------------------
TypeOK ==
    /\ answer \in Specs \cup {NONE}
    /\ seen \subseteq Specs
    /\ done \in BOOLEAN

\* an answer is a match, and no answer means that nothing matches
Sound ==
    done => IF answer = NONE THEN \A s \in Specs : ~Matches(s) ELSE Matches(answer)

\* a replacement for the answer is right wherever one for a narrower match is
NoWiderMatch ==
    (done /\ answer /= NONE) => ~\E s \in Specs : Contains(s, answer) /\ Matches(s)

Terminates == <>done
=============================================================================
