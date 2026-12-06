--------------------------- MODULE LongestConsecutive ------------------------
(***************************************************************************)
(* consec_set from library.toml (int path) as a state machine, checked     *)
(* against the `longest_consecutive` specification on every input of       *)
(* length <= MaxLen over Vals.                                             *)
(*                                                                         *)
(*   seen = set(a); best = 0                                               *)
(*   for x in seen:                                                        *)
(*       if x - 1 in seen: continue                                        *)
(*       run = 1                                                           *)
(*       while x + run in seen: run += 1                                   *)
(*       if run > best: best = run                                         *)
(*   return best                                                           *)
(*                                                                         *)
(* A set has no defined iteration order: each step picks any pending x, so *)
(* every order is checked. The walk of one run is a single step; `visits`  *)
(* counts its membership tests.                                            *)
(*                                                                         *)
(* Decoy = FALSE is consec_set.                                            *)
(* Decoy = TRUE  is consec_dupcount_decoy: sorted(a), where an equal       *)
(* neighbour also extends the run, so a repeat lengthens it                *)
(* (LongestConsecutive_decoy.cfg). The reset-on-repeat sorted decoy is     *)
(* checked in Python.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Vals, MaxLen, Decoy

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

Range(a) == { a[j] : j \in DOMAIN a }
Count(sq, v) == Cardinality({ j \in DOMAIN sq : sq[j] = v })
Max(x, y) == IF x >= y THEN x ELSE y

\* the sequence sorted() returns: a non-decreasing permutation of a
SortedPerms(a) ==
    { s \in [1..Len(a) -> Vals] :
        /\ \A p \in 1..(Len(a) - 1) : s[p] <= s[p + 1]
        /\ \A v \in Vals : Count(s, v) = Count(a, v) }

\* oracle_longest_consecutive: the largest r such that x, ..., x + r - 1 are
\* all present, for some x; 0 for the empty list.
Oracle(a) ==
    LET S == Range(a)
        Rs == { r \in 0..Len(a) : r = 0 \/ \E x \in S : \A t \in 0..(r - 1) : (x + t) \in S }
    IN CHOOSE r \in Rs : \A q \in Rs : q <= r

\* the run that starts at x, where x is present
RunAt(S, x) ==
    CHOOSE r \in 1..Cardinality(S) :
        /\ \A t \in 0..(r - 1) : (x + t) \in S
        /\ (x + r) \notin S

VARIABLES a, S, todo, best, visits, s, i, run
vars == <<a, S, todo, best, visits, s, i, run>>

Init ==
    /\ a \in Inputs
    /\ S = Range(a)
    /\ todo = IF Decoy THEN {} ELSE Range(a)
    /\ best = 0
    /\ visits = 0
    /\ s \in SortedPerms(a)
    /\ i = 1
    /\ run = 0

\* consec_set: take any pending x; walk its run only if x - 1 is absent.
StepSet ==
    /\ ~Decoy
    /\ \E x \in todo :
         /\ todo' = todo \ {x}
         /\ IF (x - 1) \in S
            THEN UNCHANGED <<best, visits>>
            ELSE /\ best' = Max(best, RunAt(S, x))
                 /\ visits' = visits + RunAt(S, x)
    /\ UNCHANGED <<a, S, s, i, run>>

\* consec_dupcount_decoy: one sorted element per step.
StepSorted ==
    /\ Decoy
    /\ i <= Len(a)
    /\ LET r == IF i > 1 /\ s[i] - s[i - 1] \in {0, 1} THEN run + 1 ELSE 1
       IN /\ run' = r
          /\ best' = Max(best, r)
    /\ i' = i + 1
    /\ UNCHANGED <<a, S, todo, visits, s>>

Finished == IF Decoy THEN i > Len(a) ELSE todo = {}

Done == Finished /\ UNCHANGED vars

Next == StepSet \/ StepSorted \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(StepSet \/ StepSorted)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ S = Range(a)
    /\ todo \subseteq S
    /\ i \in 1..(MaxLen + 1)

\* best is the longest run among the run starts already taken.
BestSoFar ==
    LET Taken == { RunAt(S, x) : x \in { y \in S \ todo : (y - 1) \notin S } }
    IN best = IF Taken = {} THEN 0 ELSE CHOOSE v \in Taken : \A w \in Taken : w <= v

\* runs from distinct starts are disjoint: every value is tested at most once.
WorkBound == visits <= Cardinality(S)

FinalCorrect == Finished => best = Oracle(a)

Terminates == <>Finished
=============================================================================
