------------------------- MODULE PermutationParity -------------------------
(***************************************************************************)
(* parity_cycles as a state machine: one cycle walk step per transition    *)
(* (mark j, follow perm[j]), a new cycle counted at each unseen start;     *)
(* sign = (-1)^(n - cycles). Checked against the oracle (parity of the     *)
(* inversion count) for every permutation of 0..n-1, n <= MaxLen. The      *)
(* under-12 inversion scan is the reference and is not modelled.           *)
(* Mode = "cycles" is parity_cyclecount_decoy, Mode = "descents"           *)
(* parity_descents_decoy: TLC should report a violation of FinalCorrect.   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, Mode

\* permutations as functions 0..n-1 -> 0..n-1 (bijections)
Perms(n) == {p \in [0..n-1 -> 0..n-1] : \A x, y \in 0..n-1 : x # y => p[x] # p[y]}
AllPerms == UNION {Perms(n) : n \in 0..MaxLen}
Size(p) == Cardinality(DOMAIN p)

Inversions(p) == Cardinality({<<x, y>> \in (DOMAIN p) \X (DOMAIN p) : x < y /\ p[x] > p[y]})
Descents(p) == Cardinality({x \in DOMAIN p : x + 1 \in DOMAIN p /\ p[x] > p[x + 1]})
Sign(k) == IF k % 2 = 1 THEN -1 ELSE 1
Oracle(p) == Sign(Inversions(p))

VARIABLES perm, seen, cycles, i, j, out, pc
vars == <<perm, seen, cycles, i, j, out, pc>>

Init ==
    /\ perm \in AllPerms
    /\ seen = {}
    /\ cycles = 0
    /\ i = 0
    /\ j = 0
    /\ out = 1
    /\ pc = "outer"

\* next start: skip seen, count a new cycle at an unseen one; past n: sign
Outer ==
    /\ pc = "outer"
    /\ IF i >= Size(perm)
       THEN /\ out' = Sign(IF Mode = "cycles" THEN cycles
                           ELSE IF Mode = "descents" THEN Descents(perm)
                           ELSE Size(perm) - cycles)
            /\ pc' = "done"
            /\ UNCHANGED <<seen, cycles, i, j>>
       ELSE IF i \in seen
            THEN i' = i + 1 /\ UNCHANGED <<seen, cycles, j, out, pc>>
            ELSE cycles' = cycles + 1 /\ j' = i /\ pc' = "walk" /\ UNCHANGED <<seen, i, out>>
    /\ UNCHANGED perm

\* one step of the cycle walk: mark j, follow perm[j]; back at a seen item: next start
Walk ==
    /\ pc = "walk"
    /\ IF j \in seen
       THEN pc' = "outer" /\ i' = i + 1 /\ UNCHANGED <<seen, j>>
       ELSE seen' = seen \cup {j} /\ j' = perm[j] /\ UNCHANGED <<i, pc>>
    /\ UNCHANGED <<perm, cycles, out>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Outer \/ Walk \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Outer \/ Walk)

-----------------------------------------------------------------------------
TypeOK ==
    /\ perm \in AllPerms
    /\ seen \subseteq DOMAIN perm
    /\ cycles \in 0..MaxLen
    /\ i \in 0..MaxLen
    /\ out \in {-1, 1}
    /\ pc \in {"outer", "walk", "done"}

\* every start before i is seen, and each counted cycle has its least item before or at i
Inv ==
    /\ pc = "outer" => \A x \in 0..i-1 : x \in seen
    /\ pc = "walk" => i \in seen \/ j = i
    /\ cycles <= Cardinality(seen) + 1

FinalCorrect == pc = "done" => out = Oracle(perm)

Terminates == <>(pc = "done")
=============================================================================
