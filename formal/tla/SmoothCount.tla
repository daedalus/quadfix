------------------------------ MODULE SmoothCount ------------------------------
(***************************************************************************)
(* smooth_count_walk from library.toml as a state machine, checked against *)
(* the B-smooth count (oracle_smooth_count) for every L in 0..MaxL and B in *)
(* 0..MaxB.                                                                *)
(*                                                                         *)
(*   stack = [(1, 0)]; count = 0                                           *)
(*   while stack:                                                          *)
(*       value, first = stack.pop(); count += 1                            *)
(*       for j in range(first, len(primes)):                               *)
(*           if value * primes[j] > L: break                               *)
(*           stack.append((value * primes[j], j))                          *)
(*                                                                         *)
(* An entry keeps its least allowed prime q instead of an index into the   *)
(* primes <= min(B, L). Every value is made once, so the stack is a set;   *)
(* one step pops an entry and pushes all its children. Strict = 1 bounds   *)
(* the children by < L, which is smooth_count_strict_decoy. TLC should     *)
(* report a violation (SmoothCount_decoy.cfg): L = 2, B = 2 gives 1.       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxL, MaxB, Strict

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* every prime factor of m lies in lo..hi
Within(m, lo, hi) == \A e \in 2..m : (IsPrime(e) /\ m % e = 0) => lo <= e /\ e <= hi

Oracle(L, B) == Cardinality({k \in 1..L : Within(k, 2, B)})

\* the numbers an entry (v, q) still makes: v * m <= L, m's prime factors in q..B
Gen(L, B, v, q) == {k \in v..L : k % v = 0 /\ Within(k \div v, q, B)}

RECURSIVE Owed(_, _, _)
Owed(L, B, S) == IF S = {} THEN 0
                 ELSE LET e == CHOOSE x \in S : TRUE
                      IN Cardinality(Gen(L, B, e[1], e[2])) + Owed(L, B, S \ {e})

Fits(x, L) == IF Strict = 1 THEN x < L ELSE x <= L

VARIABLES L, B, stack, count, pc
vars == <<L, B, stack, count, pc>>

Init ==
    /\ L \in 0..MaxL
    /\ B \in 0..MaxB
    /\ stack = IF L < 1 THEN {} ELSE {<<1, 2>>}
    /\ count = 0
    /\ pc = "walk"

Walk ==
    /\ pc = "walk"
    /\ IF stack # {}
       THEN LET e == CHOOSE x \in stack : TRUE
                v == e[1]
                q == e[2]
            IN /\ stack' = (stack \ {e}) \cup
                           {<<v * p, p>> : p \in {r \in q..B : IsPrime(r) /\ r <= L /\ Fits(v * r, L)}}
               /\ count' = count + 1
               /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<stack, count>>
    /\ UNCHANGED <<L, B>>

Done == pc = "done" /\ UNCHANGED vars

Next == Walk \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Walk)

-----------------------------------------------------------------------------
TypeOK ==
    /\ L \in 0..MaxL
    /\ B \in 0..MaxB
    /\ count \in 0..MaxL
    /\ pc \in {"walk", "done"}

\* each smooth number is counted or still owed by exactly one entry
Accounted == pc = "walk" => count + Owed(L, B, stack) = Oracle(L, B)

\* no value sits on the stack twice
Distinct == \A x, y \in stack : x[1] = y[1] => x = y

FinalCorrect == pc = "done" => count = Oracle(L, B)

Terminates == <>(pc = "done")
=============================================================================
