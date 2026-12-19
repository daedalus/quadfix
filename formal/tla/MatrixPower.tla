----------------------------- MODULE MatrixPower -----------------------------
(***************************************************************************)
(* matpow_squaring from library.toml (exact-int path) as a state machine,  *)
(* checked against the `matrix_power` specification (oracle_matrix_power: *)
(* the identity multiplied by A, k times) on every n x n matrix over Vals  *)
(* for n <= MaxN and every k in 0..MaxK.                                   *)
(*                                                                         *)
(*   R = identity; P = A                                                   *)
(*   while k > 0:                                    # one step per bit    *)
(*       if k & 1: R = R * P                                               *)
(*       k >>= 1                                                           *)
(*       if k: P = P * P                                                   *)
(*                                                                         *)
(* The guarded loop (non-int cells, a non-square A, a non-int k) is the    *)
(* reference loop, checked in Python.                                      *)
(*                                                                         *)
(* Form = "squaring" is matpow_squaring. Form = "repeat" is the plain loop *)
(* (R = R * A, one multiplication per step); with FromA = TRUE it is       *)
(* matpow_k0_decoy: R starts at A and the loop runs k - 1 times. TLC       *)
(* should report a violation (MatrixPower_decoy.cfg): <<<<0>>>> with k = 0 *)
(* gives <<<<0>>>>, not <<<<1>>>>.                                         *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, MaxK, Form, FromA

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..1

Mats(n) == [1..n -> [1..n -> Vals]]
Inputs == UNION { Mats(n) : n \in 0..MaxN }

VARIABLES A, k0, k, R, P
vars == <<A, k0, k, R, P>>

N == Len(A)

Id == [r \in 1..N |-> [c \in 1..N |-> IF r = c THEN 1 ELSE 0]]

RECURSIVE Dot(_, _, _, _, _)
Dot(X, Y, r, c, t) == IF t = 0 THEN 0 ELSE Dot(X, Y, r, c, t - 1) + X[r][t] * Y[t][c]

Mul(X, Y) == [r \in 1..N |-> [c \in 1..N |-> Dot(X, Y, r, c, N)]]

\* oracle_matrix_power: the identity multiplied by X, e times
RECURSIVE Pow(_, _)
Pow(X, e) == IF e <= 0 THEN Id ELSE Mul(Pow(X, e - 1), X)

Init ==
    /\ A \in Inputs
    /\ k0 \in 0..MaxK
    /\ k = IF Form = "repeat" /\ FromA THEN k0 - 1 ELSE k0
    /\ R = IF Form = "repeat" /\ FromA THEN A ELSE Id
    /\ P = A

\* one bit of k: R takes P when the bit is set, P squares while bits remain
Square ==
    /\ Form = "squaring"
    /\ k > 0
    /\ R' = IF k % 2 = 1 THEN Mul(R, P) ELSE R
    /\ k' = k \div 2
    /\ P' = IF k \div 2 > 0 THEN Mul(P, P) ELSE P
    /\ UNCHANGED <<A, k0>>

\* the plain loop: one multiplication by A
Repeat ==
    /\ Form = "repeat"
    /\ k > 0
    /\ R' = Mul(R, A)
    /\ k' = k - 1
    /\ UNCHANGED <<A, k0, P>>

Done == k <= 0 /\ UNCHANGED vars

Next == Square \/ Repeat \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Square \/ Repeat)

-----------------------------------------------------------------------------
TypeOK ==
    /\ A \in Inputs
    /\ k0 \in 0..MaxK
    /\ k \in -1..MaxK

\* the squaring loop invariant: R * P^k = A^k0
SquaringInvariant == Form = "squaring" => Mul(R, Pow(P, k)) = Pow(A, k0)

\* P is A raised to a power of two
PIsPowerOfA == Form = "squaring" => \E e \in 0..MaxK : P = Pow(A, 2 ^ e)

FinalCorrect == k <= 0 => R = Pow(A, k0)

Terminates == <>(k <= 0)
=============================================================================
