------------------------------ MODULE Legendre ------------------------------
(***************************************************************************)
(* legendre_euler from library.toml as a state machine, checked against    *)
(* the `legendre` specification (oracle_legendre) for every 1 <= q <= MaxQ *)
(* and 0 <= p <= MaxQ. An odd q > 2 is tested for primality by trial       *)
(* division; a prime q takes Euler's criterion, anything else the scan.    *)
(*                                                                         *)
(*   if q > 2 and q % 2 == 1:                                              *)
(*       i = 3                                                             *)
(*       while i * i <= q and q % i: i += 2                                *)
(*       if i * i > q:                                                     *)
(*           r = pow(p, (q - 1) // 2, q)                                   *)
(*           return -1 if r == q - 1 else r                                *)
(*   scan: 0 if p % q == 0, 1 if some x * x % q == p % q, else -1          *)
(*                                                                         *)
(* Checked = FALSE is legendre_unchecked_decoy (Euler's criterion for      *)
(* every odd q). TLC should report a violation (Legendre_decoy.cfg):      *)
(* legendre(2, 9) returns 7. pow is the repeated product it denotes.       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxQ, Checked

\* oracle_legendre: 0 if q divides p, 1 if p is a square mod q, else -1
Oracle(p, q) ==
    IF p % q = 0 THEN 0
    ELSE IF \E x \in 0..(q - 1) : x * x % q = p % q THEN 1 ELSE -1

IsPrime(q) == q > 1 /\ \A d \in 2..(q - 1) : q % d # 0

\* pow(b, e, m): b multiplied e times, reduced at every step
RECURSIVE PowMod(_, _, _)
PowMod(b, e, m) == IF e = 0 THEN 1 % m ELSE (PowMod(b, e - 1, m) * b) % m

VARIABLES p, q, i, x, res, pc
vars == <<p, q, i, x, res, pc>>

Init ==
    /\ q \in 1..MaxQ
    /\ p \in 0..MaxQ
    /\ i = 3
    /\ x = 0
    /\ res = 0
    /\ pc = "start"

\* if q > 2 and q % 2 == 1: primality test (or none, for the decoy)
Start ==
    /\ pc = "start"
    /\ IF q > 2 /\ q % 2 = 1
       THEN pc' = IF Checked THEN "trial" ELSE "euler"
       ELSE pc' = "scan0"
    /\ UNCHANGED <<p, q, i, x, res>>

\* while i * i <= q and q % i: i += 2; then if i * i > q: Euler
Trial ==
    /\ pc = "trial"
    /\ IF i * i <= q /\ q % i # 0
       THEN i' = i + 2 /\ UNCHANGED pc
       ELSE pc' = (IF i * i > q THEN "euler" ELSE "scan0") /\ UNCHANGED i
    /\ UNCHANGED <<p, q, x, res>>

\* r = pow(p, (q - 1) // 2, q); return -1 if r == q - 1 else r
Euler ==
    /\ pc = "euler"
    /\ LET r == PowMod(p, (q - 1) \div 2, q)
       IN res' = IF r = q - 1 THEN -1 ELSE r
    /\ pc' = "done"
    /\ UNCHANGED <<p, q, i, x>>

\* if p % q == 0: return 0
Scan0 ==
    /\ pc = "scan0"
    /\ IF p % q = 0 THEN res' = 0 /\ pc' = "done" ELSE pc' = "scan" /\ UNCHANGED res
    /\ UNCHANGED <<p, q, i, x>>

\* for x in range(q): if x * x % q == p % q: return 1; then return -1
Scan ==
    /\ pc = "scan"
    /\ IF x >= q THEN res' = -1 /\ pc' = "done" /\ UNCHANGED x
       ELSE IF x * x % q = p % q THEN res' = 1 /\ pc' = "done" /\ UNCHANGED x
       ELSE x' = x + 1 /\ UNCHANGED <<res, pc>>
    /\ UNCHANGED <<p, q, i>>

Done == pc = "done" /\ UNCHANGED vars

Next == Start \/ Trial \/ Euler \/ Scan0 \/ Scan \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Start \/ Trial \/ Euler \/ Scan0 \/ Scan)

-----------------------------------------------------------------------------
TypeOK ==
    /\ q \in 1..MaxQ /\ p \in 0..MaxQ
    /\ i \in 3..(MaxQ + 2)
    /\ x \in 0..MaxQ
    /\ res \in -1..MaxQ
    /\ pc \in {"start", "trial", "euler", "scan0", "scan", "done"}

\* The trial loop only passes divisors that do not divide q.
NoDivisorBelow == pc = "trial" => \A d \in 3..(i - 1) : q % d # 0

\* Euler's criterion is only reached for a prime q.
EulerOnPrime == pc = "euler" => IsPrime(q)

\* Same result as the oracle.
FinalCorrect == pc = "done" => res = Oracle(p, q)

Terminates == <>(pc = "done")
=============================================================================
