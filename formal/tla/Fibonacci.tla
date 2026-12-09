------------------------------ MODULE Fibonacci -----------------------------
(***************************************************************************)
(* fibonacci_loop from library.toml as a state machine, checked against    *)
(* the `fibonacci` specification (oracle_fibonacci) for every n <= MaxN.   *)
(*                                                                         *)
(*   a, b = 0, 1                                                           *)
(*   for _ in range(n): a, b = b, a + b                                    *)
(*   return a                                                              *)
(*                                                                         *)
(* BadSeeds = TRUE is fibonacci_seeds_decoy (a, b start at 1, 1).           *)
(* TLC should report a violation (Fibonacci_decoy.cfg).                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, BadSeeds

\* oracle_fibonacci: F(0) = 0, F(1) = 1, F(k) = F(k-1) + F(k-2)
RECURSIVE Fib(_)
Fib(n) == IF n = 0 THEN 0
          ELSE IF n = 1 THEN 1
          ELSE Fib(n - 1) + Fib(n - 2)

VARIABLES n, i, a, b, result, pc
vars == <<n, i, a, b, result, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ i = 0
    /\ a = IF BadSeeds THEN 1 ELSE 0
    /\ b = 1
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < n
       THEN /\ a' = b
            /\ b' = a + b
            /\ i' = i + 1
            /\ UNCHANGED <<result, pc>>
       ELSE /\ result' = a
            /\ pc' = "done"
            /\ UNCHANGED <<i, a, b>>
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 0..MaxN
    /\ a \in Nat
    /\ b \in Nat
    /\ pc \in {"run", "done"}

\* The pair is (F(i), F(i + 1)) after i steps.
PairCorrect == pc = "run" => a = Fib(i) /\ b = Fib(i + 1)

\* Same result as the oracle.
FinalCorrect == pc = "done" => result = Fib(n)

\* The counter never passes n.
Bounded == i <= n

Terminates == <>(pc = "done")
=============================================================================
