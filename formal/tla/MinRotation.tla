----------------------------- MODULE MinRotation -----------------------------
(***************************************************************************)
(* min_rotation_two_pointer from library.toml as a state machine, checked  *)
(* against the `min_rotation` specification (oracle_min_rotation) for      *)
(* every binary string of length <= MaxLen.                                *)
(*                                                                         *)
(*   i, j, k = 0, 1, 0                                                     *)
(*   while i < n and j < n and k < n:                                      *)
(*       a, b = s[(i + k) % n], s[(j + k) % n]                             *)
(*       if a == b: k += 1; continue                                       *)
(*       if a > b: i += k + 1                                              *)
(*       else:     j += k + 1                                              *)
(*       if i == j: j += 1                                                 *)
(*       k = 0                                                             *)
(*   return min(i, j)                                                      *)
(*                                                                         *)
(* LastTie = 1 returns max(i, j) when every rotation ties, which is        *)
(* min_rotation_last_tie_decoy. TLC should report a violation              *)
(* (MinRotation_decoy.cfg): s = "00" returns 1, not 0.                     *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxLen, LastTie

Min2(x, y) == IF x < y THEN x ELSE y
Max2(x, y) == IF x > y THEN x ELSE y

VARIABLES s, n, i, j, k, pc
vars == <<s, n, i, j, k, pc>>

\* the character of rotation m at offset t (0-based, as in Python)
R(m, t) == s[((m + t) % n) + 1]

\* rotation a is lexicographically <= rotation b, and the same string when equal
Equal(a, b) == \A t \in 0..(n - 1) : R(a, t) = R(b, t)
Below(a, b) ==
    \E t \in 0..(n - 1) : (\A u \in 0..(t - 1) : R(a, u) = R(b, u)) /\ R(a, t) < R(b, t)

\* oracle_min_rotation: the smallest index among the smallest rotations
IsLeast(m) == \A m2 \in 0..(n - 1) :
    /\ (Equal(m, m2) \/ Below(m, m2))
    /\ (Equal(m, m2) => m <= m2)
Oracle == IF n = 0 THEN 0 ELSE CHOOSE m \in 0..(n - 1) : IsLeast(m)

Init ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ i = 0
    /\ j = 1
    /\ k = 0
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF i < n /\ j < n /\ k < n
       THEN /\ pc' = "loop"
            /\ LET a == R(i, k)
                   b == R(j, k)
                   i1 == IF a > b THEN i + k + 1 ELSE i
                   j1 == IF a > b THEN j ELSE j + k + 1
               IN IF a = b
                  THEN /\ k' = k + 1
                       /\ UNCHANGED <<i, j>>
                  ELSE /\ i' = i1
                       /\ j' = IF i1 = j1 THEN j1 + 1 ELSE j1
                       /\ k' = 0
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<i, j, k>>
    /\ UNCHANGED <<s, n>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

Result == IF LastTie = 1 /\ n > 0 /\ k = n THEN Max2(i, j) ELSE Min2(i, j)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ i \in 0..(2 * n + 1) /\ j \in 0..(2 * n + 2) /\ k \in 0..n
    /\ pc \in {"loop", "done"}

\* no candidate below min(i, j) can start the smallest rotation (the loser is skipped)
NoBetterBelow ==
    n > 0 => \A m \in 0..(Min2(Min2(i, j), n) - 1) : m # Oracle

\* Same result as the oracle.
FinalCorrect == pc = "done" => Result = Oracle

Terminates == <>(pc = "done")
=============================================================================
