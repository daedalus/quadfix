------------------------------ MODULE ModularInverse ------------------------------
(***************************************************************************)
(* modinv_egcd from library.toml as a state machine, checked against the    *)
(* `modular_inverse` specification on every a in 0..MaxA, m in 1..MaxM.     *)
(* The extended Euclid keeps the Bezout coefficients of both rows:          *)
(*                                                                          *)
(*   old_r, r = a, m;  old_s, s = 1, 0;  old_t, t = 0, 1                     *)
(*   while r:                                                              *)
(*       q = old_r // r                                                    *)
(*       old_r, r = r, old_r - q * r                                        *)
(*       old_s, s = s, old_s - q * s                                        *)
(*       old_t, t = t, old_t - q * t                                        *)
(*   return None if old_r != 1 else old_s % m                               *)
(*                                                                          *)
(* The output is -1 where Python returns None. NoGcd = TRUE skips the gcd   *)
(* check (modinv_nogcd_decoy): (2, 4) gives 1, not None (ModularInverse_    *)
(* decoy.cfg). Negative a are checked in Python: TLA's \div is the positive *)
(* one.                                                                     *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxA, MaxM, NoGcd

Inputs == (0..MaxA) \X (1..MaxM)

RECURSIVE Gcd(_, _)
Gcd(x, y) == IF y = 0 THEN x ELSE Gcd(y, x % y)

RECURSIVE Scan(_, _, _)
Scan(x, k, mm) == IF k = mm THEN -1
                  ELSE IF ((x * k - 1) % mm) = 0 THEN k
                  ELSE Scan(x, k + 1, mm)

Oracle(x, mm) == Scan(x, 0, mm)

VARIABLES a, m, old_r, r, old_s, s, old_t, t, out, pc
vars == <<a, m, old_r, r, old_s, s, old_t, t, out, pc>>

Init ==
    /\ a \in 0..MaxA
    /\ m \in 1..MaxM
    /\ old_r = a /\ r = m
    /\ old_s = 1 /\ s = 0
    /\ old_t = 0 /\ t = 1
    /\ out = -1
    /\ pc = "loop"

Loop ==
    /\ pc = "loop" /\ r # 0
    /\ LET q == old_r \div r
       IN /\ old_r' = r
          /\ r' = old_r - q * r
          /\ old_s' = s
          /\ s' = old_s - q * s
          /\ old_t' = t
          /\ t' = old_t - q * t
    /\ UNCHANGED <<a, m, out, pc>>

Finish ==
    /\ pc = "loop" /\ r = 0
    /\ out' = IF old_r = 1 \/ NoGcd THEN old_s % m ELSE -1
    /\ pc' = "done"
    /\ UNCHANGED <<a, m, old_r, r, old_s, s, old_t, t>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in 0..MaxA /\ m \in 1..MaxM
    /\ old_r \in -MaxM..MaxM /\ r \in 0..MaxM
    /\ old_s \in -MaxM..MaxM /\ s \in -MaxM..MaxM
    /\ old_t \in -MaxM..MaxM /\ t \in -MaxM..MaxM
    /\ out \in -1..MaxM - 1
    /\ pc \in {"loop", "done"}

\* both rows keep their Bezout identity, old_s * a + old_t * m = old_r
Bezout == old_s * a + old_t * m = old_r /\ s * a + t * m = r

\* the pairs keep the gcd of the input
GcdCorrect == Gcd(old_r, r) = Gcd(a, m)

FinalCorrect == pc = "done" => out = Oracle(a, m)

Terminates == <>(pc = "done")
====================================================================================
