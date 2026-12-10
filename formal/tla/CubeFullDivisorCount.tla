------------------------- MODULE CubeFullDivisorCount -------------------------
(***************************************************************************)
(* cube_full_divisor_count_walk from library.toml as a state machine,      *)
(* checked against the per-k divisor count                                 *)
(* (oracle_cube_full_divisor_count) for every N in 0..MaxN.                *)
(*                                                                         *)
(*   stack = [(1, 0)]; total = 0                                           *)
(*   while stack:                                                          *)
(*       c, first = stack.pop(); total += N // c                           *)
(*       for j in range(first, len(primes)):    # primes <= N^(1/3)        *)
(*           q = c * p^3; if q > N: break                                  *)
(*           while q <= N: stack.append((q, j + 1)); q *= p                *)
(*                                                                         *)
(* An entry keeps the least prime it may still use instead of an index.    *)
(* Every cube-full value is made once, so the stack is a set; one step     *)
(* pops an entry and pushes all its children. Cubes = 1 makes only 1 and   *)
(* the prime cubes, which is cube_full_divisor_count_cubes_decoy. TLC      *)
(* should report a violation (CubeFullDivisorCount_decoy.cfg): N = 16      *)
(* gives 18.                                                               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Cubes

IsPrime(q) == q >= 2 /\ \A e \in 2..(q - 1) : q % e # 0

\* every prime factor of m divides it at least cubed (1 included)
CubeFull(m) == \A p \in 2..m : (IsPrime(p) /\ m % p = 0) => m % (p * p * p) = 0

\* the cube-full values up to MaxN and the least prime of each (computed once)
CF == {m \in 1..MaxN : CubeFull(m)}
MinP == [m \in CF |-> IF m = 1 THEN MaxN + 1 ELSE CHOOSE p \in 2..m : m % p = 0 /\ IsPrime(p)]

\* the oracle: for every k <= N its cube-full divisors
Table == [N \in 0..MaxN |-> Cardinality({<<k, d>> \in (1..N) \X CF : d <= k /\ k % d = 0})]

\* N // c' summed over a set of distinct c'
RECURSIVE SumQuot(_, _)
SumQuot(N, S) == IF S = {} THEN 0
                 ELSE LET x == CHOOSE y \in S : TRUE IN N \div x + SumQuot(N, S \ {x})

\* the cube-full values an entry (c, q) still makes: c * m, m cube-full on primes >= q
Gen(N, c, q) == {c * m : m \in {x \in CF : c * x <= N /\ MinP[x] >= q}}

RECURSIVE Owed(_, _)
Owed(N, S) == IF S = {} THEN 0
              ELSE LET e == CHOOSE x \in S : TRUE
                   IN SumQuot(N, Gen(N, e[1], e[2])) + Owed(N, S \ {e})

\* the children of (c, q): c * p^a for primes p >= q and a >= 3 (decoy: c = 1, a = 3 only)
Children(N, c, q) ==
    LET ps == {p \in q..N : IsPrime(p) /\ c * p * p * p <= N}
    IN IF Cubes = 1
       THEN IF c = 1 THEN {<<p * p * p, N + 1>> : p \in ps} ELSE {}
       ELSE {<<c * p ^ a, p + 1>> : <<p, a>> \in {<<p, a>> \in ps \X (3..8) : c * p ^ a <= N}}

VARIABLES N, stack, total, pc
vars == <<N, stack, total, pc>>

Init ==
    /\ N \in 0..MaxN
    /\ stack = IF N < 1 THEN {} ELSE {<<1, 2>>}
    /\ total = 0
    /\ pc = "walk"

Walk ==
    /\ pc = "walk"
    /\ IF stack # {}
       THEN LET e == CHOOSE x \in stack : TRUE
            IN /\ stack' = (stack \ {e}) \cup Children(N, e[1], e[2])
               /\ total' = total + N \div e[1]
               /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<stack, total>>
    /\ UNCHANGED N

Done == pc = "done" /\ UNCHANGED vars

Next == Walk \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Walk)

-----------------------------------------------------------------------------
TypeOK ==
    /\ N \in 0..MaxN
    /\ pc \in {"walk", "done"}

\* every cube-full c <= N is added or still owed by exactly one entry
Accounted == pc = "walk" => total + Owed(N, stack) = Table[N]

\* no value sits on the stack twice
Distinct == \A x, y \in stack : x[1] = y[1] => x = y

FinalCorrect == pc = "done" => total = Table[N]

Terminates == <>(pc = "done")
=============================================================================
