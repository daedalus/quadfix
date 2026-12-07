--------------------------- MODULE PrimeFactors -----------------------------
(***************************************************************************)
(* prime_factors_sqrt from library.toml as a state machine, checked        *)
(* against the `prime_factors` specification (oracle_prime_factors) for    *)
(* every 4 <= n <= MaxN. Below 4 the library runs the scan (the reference  *)
(* form, covered by the Python spec); the model is the square-root branch. *)
(*                                                                         *)
(*   factors = []; i = 2                                                   *)
(*   while i * i <= n:                                                     *)
(*       while n % i == 0:                                                 *)
(*           n //= i; factors.append(i)                                    *)
(*       i += 1                                                            *)
(*   if n > 1: factors.append(n)                                           *)
(*                                                                         *)
(* Strict = TRUE is prime_factors_strict_decoy (`i * i < n`). TLC should   *)
(* report a violation (PrimeFactors_decoy.cfg): n = 4 gives [4].           *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Strict

\* oracle_prime_factors: the smallest divisor >= 2 taken out repeatedly
RECURSIVE Fact(_)
Fact(m) ==
    IF m <= 1 THEN <<>>
    ELSE LET d == CHOOSE d \in 2..m : m % d = 0 /\ \A e \in 2..(d - 1) : m % e # 0
         IN <<d>> \o Fact(m \div d)

RECURSIVE Prod(_)
Prod(s) == IF s = <<>> THEN 1 ELSE Head(s) * Prod(Tail(s))

VARIABLES n0, n, i, fs, pc
vars == <<n0, n, i, fs, pc>>

Init ==
    /\ n0 \in 4..MaxN
    /\ n = n0
    /\ i = 2
    /\ fs = <<>>
    /\ pc = "outer"

\* while i * i <= n (strict: i * i < n)
InRange == IF Strict THEN i * i < n ELSE i * i <= n

Outer ==
    /\ pc = "outer"
    /\ IF InRange THEN pc' = "inner" ELSE pc' = "tail"
    /\ UNCHANGED <<n0, n, i, fs>>

\* while n % i == 0: n //= i; factors.append(i); then i += 1
Inner ==
    /\ pc = "inner"
    /\ IF n % i = 0
       THEN n' = n \div i /\ fs' = Append(fs, i) /\ UNCHANGED <<i, pc>>
       ELSE i' = i + 1 /\ pc' = "outer" /\ UNCHANGED <<n, fs>>
    /\ UNCHANGED n0

\* if n > 1: factors.append(n); the leftover is consumed (n = 1) so ProductKept still holds
Rest ==
    /\ pc = "tail"
    /\ fs' = IF n > 1 THEN Append(fs, n) ELSE fs
    /\ n' = 1
    /\ pc' = "done"
    /\ UNCHANGED <<n0, i>>

Done == pc = "done" /\ UNCHANGED vars

Next == Outer \/ Inner \/ Rest \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Outer \/ Inner \/ Rest)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n0 \in 4..MaxN
    /\ n \in 1..MaxN
    /\ i \in 2..(MaxN + 1)
    /\ pc \in {"outer", "inner", "tail", "done"}

\* Dividing out i keeps the product: what is left times what was taken is n0.
ProductKept == n * Prod(fs) = n0

\* No divisor below i is left in n: the next factor found is prime.
NoSmallDivisor == \A d \in 2..(i - 1) : n % d # 0

\* O(sqrt n) steps: i never passes isqrt(n0) + 1.
RootBound == (i - 1) * (i - 1) <= n0

\* Same result as the oracle.
FinalCorrect == pc = "done" => fs = Fact(n0)

Terminates == <>(pc = "done")
=============================================================================
