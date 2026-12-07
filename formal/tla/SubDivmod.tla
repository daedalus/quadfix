------------------------------ MODULE SubDivmod ------------------------------
(***************************************************************************)
(* sub_divmod_loop from library.toml as a state machine, checked against  *)
(* the `sub_divmod` specification (oracle_sub_divmod) for every           *)
(* 1 <= d <= MaxD and 0 <= n <= MaxN. The replacement is the builtin      *)
(* divmod(n, d), so the model checks the reference loop.                  *)
(*                                                                        *)
(*   r = 0                                                                *)
(*   while d <= n:                                                        *)
(*       n -= d                                                           *)
(*       r += 1                                                           *)
(*   return r, n                                                          *)
(*                                                                        *)
(* Strict = 1 is sub_divmod_strict_decoy (`while d < n`). TLC should      *)
(* report a violation (SubDivmod_decoy.cfg): sub_divmod(1, 1) returns     *)
(* (0, 1).                                                                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxD, MaxN, Strict

\* oracle_sub_divmod: the (q, r) with n == q * d + r and 0 <= r < d
DivmodCorrect(d, n, q, r) == n = d * q + r /\ r < d

VARIABLES d0, n0, n, r, pc
vars == <<d0, n0, n, r, pc>>

Init ==
    /\ d0 \in 1..MaxD
    /\ n0 \in 0..MaxN
    /\ n = n0
    /\ r = 0
    /\ pc = "loop"

\* while d <= n: n -= d; r += 1   (Strict = 1: while d < n)
Loop ==
    /\ pc = "loop"
    /\ IF n >= d0 + Strict
       THEN /\ n' = n - d0 /\ r' = r + 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<n, r>>
    /\ UNCHANGED <<d0, n0>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ d0 \in 1..MaxD /\ n0 \in 0..MaxN
    /\ n \in 0..MaxN
    /\ r \in 0..MaxN
    /\ pc \in {"loop", "done"}

\* n and r together always decompose n0: every step trades one d for one r
DecomposeKept == n0 = n + d0 * r

\* Same result as the oracle.
FinalCorrect == pc = "done" => DivmodCorrect(d0, n0, r, n)

Terminates == <>(pc = "done")
=============================================================================
