------------------------------ MODULE Factorial -----------------------------
(***************************************************************************)
(* factorial_tree from library.toml as a state machine, checked against    *)
(* the `factorial` specification (oracle_factorial) for every n <= MaxN.   *)
(*                                                                         *)
(*   factors = range(2, n + 1)                                             *)
(*   if len(factors) < CUTOFF: running product                             *)
(*   nums = list(factors)                                                  *)
(*   while len(nums) > 1:                                                  *)
(*       nums = pairwise products + the odd tail                           *)
(*   return nums[0]                                                        *)
(*                                                                         *)
(* CUTOFF is 512 in the library; Cutoff here is small so that both         *)
(* branches are reached. TLC integers are 32 bits: MaxN = 12 keeps n!      *)
(* below 2^31.                                                             *)
(*                                                                         *)
(* Drop = TRUE is factorial_drop_odd_decoy (no cutoff, odd tail dropped).  *)
(* TLC should report a violation (Factorial_decoy.cfg).                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Cutoff, Drop

\* oracle_factorial: n! = n * (n - 1)!, 0! = 1
RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)

RECURSIVE Prod(_)
Prod(s) == IF s = << >> THEN 1 ELSE Head(s) * Prod(Tail(s))

\* range(2, n + 1)
Range(n) == [k \in 1..(IF n < 2 THEN 0 ELSE n - 1) |-> k + 1]

VARIABLES n, factors, nums, i, result, pc
vars == <<n, factors, nums, i, result, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ factors = Range(n)
    /\ nums = factors
    /\ i = 1
    /\ result = 1
    /\ pc = IF Len(Range(n)) < Cutoff THEN "run" ELSE "pair"

\* for factor in factors: result *= factor
Run ==
    /\ pc = "run"
    /\ IF i > Len(factors)
       THEN pc' = "done" /\ UNCHANGED <<i, result>>
       ELSE result' = result * factors[i] /\ i' = i + 1 /\ UNCHANGED pc
    /\ UNCHANGED <<n, factors, nums>>

\* nums = [a * b for a, b in zip(nums[::2], nums[1::2])] + nums[len(nums) // 2 * 2:]
Pair ==
    /\ pc = "pair"
    /\ IF Len(nums) <= 1
       THEN /\ result' = IF nums = << >> THEN 1 ELSE nums[1]
            /\ pc' = "done"
            /\ UNCHANGED nums
       ELSE LET h == Len(nums) \div 2
                tail == IF Drop THEN << >> ELSE SubSeq(nums, 2 * h + 1, Len(nums))
            IN /\ nums' = [k \in 1..h |-> nums[2 * k - 1] * nums[2 * k]] \o tail
               /\ UNCHANGED <<pc, result>>
    /\ UNCHANGED <<n, factors, i>>

Done == pc = "done" /\ UNCHANGED vars

Next == Run \/ Pair \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Run \/ Pair)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 1..(MaxN + 1)
    /\ result \in Nat
    /\ pc \in {"run", "pair", "done"}

\* The running product is the product of the consumed factors.
RunCorrect == pc = "run" => result = Prod(SubSeq(factors, 1, i - 1))

\* Pairing keeps the product of the list: n! at every step.
PairCorrect == pc = "pair" => Prod(nums) = Fact(n)

\* Same result as the oracle.
FinalCorrect == pc = "done" => result = Fact(n)

\* Pairing never grows the list.
Bounded == pc = "pair" => Len(nums) <= Len(factors)

Terminates == <>(pc = "done")
=============================================================================
