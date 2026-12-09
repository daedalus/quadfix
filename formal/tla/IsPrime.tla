------------------------------ MODULE IsPrime ------------------------------
(***************************************************************************)
(* is_prime_sqrt from library.toml as a state machine, checked against     *)
(* the `is_prime` specification (oracle_is_prime) on the fixed integer N.  *)
(* The model follows the trial-division path for N >= 2; the Python        *)
(* `n < 2` guard returning False is outside the loop and not modelled.     *)
(*                                                                         *)
(*   d = 2                                                                 *)
(*   while d * d <= N:                                                     *)
(*       if N % d = 0: result = 0; done                                    *)
(*       d = d + 1                                                         *)
(*   result = 1                                                            *)
(*                                                                         *)
(* A divisor past sqrt(N) would pair with one below it, so stopping at     *)
(* sqrt(N) decides primality. N is a scalar constant (the cfg parser       *)
(* rejects sequence literals, and fixed small N keeps the `%` operator     *)
(* inside TLC's 32-bit integers).                                          *)
(*                                                                         *)
(* SmallOnly = TRUE is is_prime_small_decoy (divisors 2, 3, 5 only):        *)
(* FinalCorrect then checks that value against the oracle. With N = 49     *)
(* the small divisors all miss (True), the oracle is False (7 divides).    *)
(* TLC should report a violation (IsPrime_decoy.cfg).                      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS N, SmallOnly

\* exactly two divisors: 1 and itself (N >= 2 here)
OraclePrime ==
    /\ N >= 2
    /\ \A d \in 2..N - 1 : N % d # 0

\* the {2, 3, 5}-only test: prime iff N is one of them or none divides it
SmallPrime ==
    \/ N \in {2, 3, 5}
    \/ \A d \in {2, 3, 5} : N % d # 0

VARIABLES d, result, pc
vars == <<d, result, pc>>

Init ==
    /\ d = 2
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF d * d <= N
       THEN IF N % d = 0
            THEN /\ pc' = "done"
                 /\ result' = 0
                 /\ UNCHANGED <<d>>
            ELSE /\ d' = d + 1
                 /\ UNCHANGED <<result, pc>>
       ELSE /\ pc' = "done"
            /\ result' = 1
            /\ UNCHANGED <<d>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ d \in 2..N
    /\ result \in {0, 1}
    /\ pc \in {"run", "done"}

\* Same answer as the oracle; under SmallOnly the {2,3,5} answer must match.
FinalCorrect ==
    pc = "done" =>
        IF SmallOnly
        THEN SmallPrime = OraclePrime
        ELSE result = IF OraclePrime THEN 1 ELSE 0

\* The trial divisor never passes N.
Bounded == d <= N

Terminates == <>(pc = "done")
=============================================================================
