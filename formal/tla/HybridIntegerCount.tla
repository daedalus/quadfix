------------------------ MODULE HybridIntegerCount -----------------------------
(***************************************************************************)
(* hybrid_integer_count_sieve from library.toml as a two-pointer sweep,     *)
(* checked against the hybrid_integer_count specification (the every-prime- *)
(* pair oracle below) for every bound n in 2..MaxN. The sieve is trivial   *)
(* at these sizes and lives in Primes; the guard's exact comparison is the  *)
(* machine's own Valid - the float shortcut it protects is checked in      *)
(* Python.                                                                  *)
(*                                                                         *)
(*   Primes = the primes up to BitLen(n) + 1 (2^q <= n bounds every q)     *)
(*   Valid(p, q) == p^q * q^p <= n    (increasing in both p and q)         *)
(*   j = |Primes|; for idx ascending: while j > idx and not Valid: j -= 1; *)
(*   total += j - idx - every pair counted exactly once                    *)
(*                                                                         *)
(* Strict = 1 compares strictly (<), dropping the pair exactly at the      *)
(* boundary - the same defect as the library's float decoy, which drops it *)
(* by rounding (checked in Python). TLC should report a violation          *)
(* (HybridIntegerCount_decoy.cfg): n = 72 gives 0, not 1.                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxN, Strict

VARIABLES n, idx, j, total, pc
vars == <<n, idx, j, total, pc>>

BitLen == CHOOSE k \in 1..60 : 2^k <= n /\ n < 2^(k + 1)

Primes == {i \in 2..(BitLen + 1) : \A d \in 2..(i - 1) : i % d # 0}

PCount == Cardinality(Primes)

\* the k-th smallest prime, 1-based
P(k) == CHOOSE x \in Primes : Cardinality({y \in Primes : y < x}) = k - 1

\* validity, guarded by the cheap necessary condition first: the product is at
\* least 2^q * q^2 (p >= 2), so a q whose smallest product exceeds n is
\* invalid without the multiplication ever being evaluated (TLC's integers
\* overflow far below the products of irrelevant pairs)
Valid(p, q) ==
    \/ IF Strict = 1 THEN p^q * q^p < n ELSE p^q * q^p <= n

GuardedValid(p, q) ==
    /\ 2^q * q * q <= n
    /\ Valid(p, q)

\* the oracle: every prime pair counted by the correct (<=) comparison,
\* never the machine's Strict variant
OracleValid(p, q) == 2^q * q * q <= n /\ p^q * q^p <= n

OracleCount ==
    Cardinality({pair \in (Primes \X Primes) :
        pair[1] < pair[2] /\ OracleValid(pair[1], pair[2])})

Init ==
    /\ n \in 2..MaxN
    /\ idx = 1
    /\ j = PCount
    /\ total = 0
    /\ pc = "loop"

\* the pointer walks down past the invalid pairs
Step ==
    /\ pc = "loop"
    /\ idx <= PCount
    /\ j > idx
    /\ ~GuardedValid(P(idx), P(j))
    /\ j' = j - 1
    /\ UNCHANGED <<n, idx, total, pc>>

\* the head counts its remaining window and moves on
Count ==
    /\ pc = "loop"
    /\ idx <= PCount
    /\ j > idx
    /\ GuardedValid(P(idx), P(j))
    /\ total' = total + (j - idx)
    /\ idx' = idx + 1
    /\ UNCHANGED <<n, j, pc>>

\* the window is empty (j fell to idx): no pair for this or any larger head
Advance ==
    /\ pc = "loop"
    /\ idx <= PCount
    /\ j <= idx
    /\ pc' = "done"
    /\ UNCHANGED <<n, idx, j, total>>

\* every head seen
Exit ==
    /\ pc = "loop"
    /\ idx > PCount
    /\ pc' = "done"
    /\ UNCHANGED <<n, idx, j, total>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Count \/ Advance \/ Exit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Count \/ Advance \/ Exit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 2..MaxN
    /\ idx \in 1..(PCount + 1)
    /\ j \in 0..PCount
    /\ total \in 0..(PCount * PCount)
    /\ pc \in {"loop", "done"}

\* everything above the pointer was excluded for the current head (and so for
\* every later head: the products only grow with p)
ExcludedAbove ==
    \A k \in (j + 1)..PCount : ~GuardedValid(P(idx), P(k))

\* never more than the oracle's count
TotalBound == total <= OracleCount

\* Same result as the oracle.
FinalCorrect == pc = "done" => total = OracleCount

Terminates == <>(pc = "done")
=============================================================================
