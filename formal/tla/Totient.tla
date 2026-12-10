-------------------------------- MODULE Totient --------------------------------
(***************************************************************************)
(* totient_trial from library.toml as a state machine, checked against      *)
(* oracle_totient (the k in 1..n coprime to n) for every n in 1..MaxN.     *)
(*                                                                         *)
(*   phi = rest = n; p = 2                                                 *)
(*   while p * p <= rest:                                                  *)
(*       if rest % p == 0:                                                 *)
(*           while rest % p == 0: rest //= p                               *)
(*           phi -= phi // p                                               *)
(*       p += 1                                                            *)
(*   if rest > 1: phi -= phi // rest                                       *)
(*                                                                         *)
(* One step per outer iteration (the inner division loop is one step).     *)
(* Leftover = 0 skips the last line, which is totient_no_leftover_decoy.   *)
(* TLC should report a violation (Totient_decoy.cfg): n = 2 gives 2.       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Leftover

Gcd(a, b) == CHOOSE d \in 1..b : a % d = 0 /\ b % d = 0 /\
                                 \A e \in 1..b : (a % e = 0 /\ b % e = 0) => e <= d

IsPrime(q) == q >= 2 /\ \A d \in 2..(q - 1) : q % d # 0

\* oracle_totient
Oracle(n) == Cardinality({k \in 1..n : Gcd(k, n) = 1})

\* rest with every factor p removed
RECURSIVE Strip(_, _)
Strip(r, p) == IF r % p = 0 THEN Strip(r \div p, p) ELSE r

\* the prime factors of n already handled: those below p
Handled(n, p) == {q \in 2..(p - 1) : IsPrime(q) /\ n % q = 0}

VARIABLES n, phi, rest, p, pc
vars == <<n, phi, rest, p, pc>>

Init ==
    /\ n \in 1..MaxN
    /\ phi = n
    /\ rest = n
    /\ p = 2
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF p * p <= rest
       THEN /\ IF rest % p = 0
               THEN rest' = Strip(rest, p) /\ phi' = phi - phi \div p
               ELSE UNCHANGED <<rest, phi>>
            /\ p' = p + 1
            /\ UNCHANGED pc
       ELSE /\ phi' = IF Leftover = 1 /\ rest > 1 THEN phi - phi \div rest ELSE phi
            /\ pc' = "done"
            /\ UNCHANGED <<rest, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 1..MaxN
    /\ phi \in 1..MaxN
    /\ rest \in 1..MaxN
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"loop", "done"}

\* while running: rest = n without the handled primes, and phi counts 1..n with none of them
Stripped == pc = "loop" =>
    /\ \A q \in Handled(n, p) : rest % q # 0
    /\ n % rest = 0
    /\ \A d \in 2..rest : (rest % d = 0 /\ IsPrime(d)) => n % d = 0 /\ d >= p
    /\ phi = Cardinality({k \in 1..n : \A q \in Handled(n, p) : k % q # 0})

\* the replacement returns the oracle's count
FinalCorrect == pc = "done" => phi = Oracle(n)

Terminates == <>(pc = "done")
=============================================================================
