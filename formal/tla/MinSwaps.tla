------------------------------ MODULE MinSwaps ------------------------------
(***************************************************************************)
(* swaps_cycles from library.toml as a state machine, checked against the   *)
(* `min_swaps` specification: fewest swaps to sort a permutation, n minus   *)
(* the cycles of i -> p[i]. Every permutation of 1..n for n <= MaxN.        *)
(*                                                                          *)
(*   seen = {}; cycles = 0                                                  *)
(*   for i in 1..n:                                                         *)
(*       if i not in seen:                                                  *)
(*           cycles += 1                                                   *)
(*           j = i                                                         *)
(*           while j not in seen: seen.add(j); j = p[j]                    *)
(*   return n - cycles                                                     *)
(*                                                                          *)
(* Subtract = FALSE returns the cycle count (swaps_cycles_decoy):           *)
(* <<1, 2, 3>> gives 3, not 0 (MinSwaps_decoy.cfg).                         *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxN, Subtract

Perms(n) == {p \in [1..n -> 1..n] : \A v \in 1..n : \E i \in 1..n : p[i] = v}
Inputs == UNION {Perms(n) : n \in 0..MaxN}

RECURSIVE Reach(_, _, _)
Reach(p, x, S) == IF x \in S THEN S ELSE Reach(p, p[x], S \cup {x})

\* one cycle per cycle's smallest element
CycleCount(p) == Cardinality({i \in 1..Len(p) : \A j \in Reach(p, i, {}) : i <= j})

VARIABLES p, i, seen, cycles, j, out, pc
vars == <<p, i, seen, cycles, j, out, pc>>

Init ==
    /\ p \in Inputs
    /\ i = 1
    /\ seen = {}
    /\ cycles = 0
    /\ j = 0
    /\ out = 0
    /\ pc = "outer"

Outer ==
    /\ pc = "outer" /\ i <= Len(p)
    /\ IF i \in seen
       THEN UNCHANGED <<seen, cycles, j>>
       ELSE /\ cycles' = cycles + 1
            /\ j' = i
            /\ UNCHANGED seen
    /\ i' = IF i \in seen THEN i + 1 ELSE i
    /\ pc' = IF i \in seen THEN "outer" ELSE "walk"
    /\ UNCHANGED <<p, out>>

Walk ==
    /\ pc = "walk" /\ j \notin seen
    /\ seen' = seen \cup {j}
    /\ j' = p[j]
    /\ UNCHANGED <<p, i, cycles, out, pc>>

Close ==
    /\ pc = "walk" /\ j \in seen
    /\ i' = i + 1
    /\ pc' = "outer"
    /\ UNCHANGED <<p, seen, cycles, j, out>>

Finish ==
    /\ pc = "outer" /\ i > Len(p)
    /\ out' = IF Subtract THEN Len(p) - cycles ELSE cycles
    /\ pc' = "done"
    /\ UNCHANGED <<p, i, seen, cycles, j>>

Done == pc = "done" /\ UNCHANGED vars

Next == Outer \/ Walk \/ Close \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Outer \/ Walk \/ Close \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p \in Inputs
    /\ i \in 1..Len(p) + 1
    /\ seen \subseteq 1..MaxN
    /\ cycles \in 0..MaxN
    /\ j \in 0..MaxN
    /\ out \in 0..MaxN
    /\ pc \in {"outer", "walk", "done"}

\* seen is closed under p except for the edge into the walk's open end j
SeenClosed == \A k \in seen : p[k] \in seen \/ p[k] = j

FinalCorrect == pc = "done" => out = Len(p) - CycleCount(p)

Terminates == <>(pc = "done")
=============================================================================
