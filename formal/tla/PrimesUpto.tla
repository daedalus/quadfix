------------------------------ MODULE PrimesUpto ----------------------------
(***************************************************************************)
(* primes_eratosthenes from library.toml as a state machine, checked       *)
(* against the `primes_upto` specification (oracle_primes_upto) for every  *)
(* 2 <= n <= MaxN. Below 16 the library runs trial division (the reference *)
(* form, covered by the Python spec); the model is the sieve branch.       *)
(*                                                                         *)
(*   flags = [1] * (n + 1); flags[0] = flags[1] = 0                        *)
(*   for p in range(2, isqrt(n) + 1):                                      *)
(*       if flags[p]:                                                      *)
(*           flags[p * p :: p] = zeros                                     *)
(*   return [i for i, flag in enumerate(flags) if flag]                    *)
(*                                                                         *)
(* FromSquare = FALSE is primes_mark_self_decoy (striking from p, not      *)
(* p * p). TLC should report a violation (PrimesUpto_decoy.cfg).           *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, FromSquare

\* oracle_primes_upto: p is prime iff it has exactly two divisors in 1..p
IsPrime(p) == Cardinality({d \in 1..p : p % d = 0}) = 2

VARIABLES n, flags, p, m, pc
vars == <<n, flags, p, m, pc>>

Init ==
    /\ n \in 2..MaxN
    /\ flags = [i \in 0..n |-> IF i < 2 THEN 0 ELSE 1]
    /\ p = 2
    /\ m = 0
    /\ pc = "outer"

\* for p in range(2, isqrt(n) + 1): p * p <= n
Outer ==
    /\ pc = "outer"
    /\ IF p * p > n
       THEN pc' = "done" /\ UNCHANGED <<p, m>>
       ELSE IF flags[p] = 1
            THEN pc' = "strike" /\ m' = (IF FromSquare THEN p * p ELSE p) /\ UNCHANGED p
            ELSE p' = p + 1 /\ UNCHANGED <<pc, m>>
    /\ UNCHANGED <<n, flags>>

\* flags[p * p :: p] = zeros, one multiple per step
Strike ==
    /\ pc = "strike"
    /\ IF m > n
       THEN pc' = "outer" /\ p' = p + 1 /\ UNCHANGED <<flags, m>>
       ELSE flags' = [flags EXCEPT ![m] = 0] /\ m' = m + p /\ UNCHANGED <<pc, p>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Outer \/ Strike \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Outer \/ Strike)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 2..MaxN
    /\ flags \in [0..n -> {0, 1}]
    /\ p \in 2..(MaxN + 1)
    /\ pc \in {"outer", "strike", "done"}

\* A prime is never struck: the sieve only removes proper multiples.
PrimesKept == \A i \in 2..n : IsPrime(i) => flags[i] = 1

\* Struck numbers (beyond 0 and 1) are composite.
StruckAreComposite == \A i \in 2..n : flags[i] = 0 => ~IsPrime(i)

\* Same result as the oracle.
FinalCorrect ==
    pc = "done" =>
        {i \in 0..n : flags[i] = 1} = {i \in 2..n : IsPrime(i)}

Terminates == <>(pc = "done")
=============================================================================
