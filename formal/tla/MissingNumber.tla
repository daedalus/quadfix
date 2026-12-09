---------------------------- MODULE MissingNumber ---------------------------
(***************************************************************************)
(* missing_number_xor from library.toml as a state machine, checked        *)
(* against the `missing_number` specification (oracle_missing_number) on   *)
(* every valid input of length <= 3: a permutation of 0..n missing one     *)
(* value `miss`.                                                           *)
(*                                                                         *)
(*   result = n                                                            *)
(*   for i, v in enumerate(a): result ^= i ^ v                             *)
(*                                                                         *)
(* After i elements, result = n ^ miss ^ (xor of a[i:]) ^ (xor of i..n):   *)
(* every processed value cancels its index twin. TLA+ has no xor on        *)
(* integers, so Xor below is defined bit by bit.                           *)
(*                                                                         *)
(* BadSum = TRUE is missing_number_wrong_max_decoy: the top of the range   *)
(* is taken as n - 1, so [0, 2] gives (1*2)/2 - 2 = -1, not miss = 1.       *)
(* TLC should report a violation (MissingNumber_decoy.cfg).                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS BadSum

RECURSIVE Xor(_, _)
Xor(x, y) ==
    IF x = 0 THEN y
    ELSE IF y = 0 THEN x
    ELSE LET bit == IF x % 2 # y % 2 THEN 1 ELSE 0
         IN bit + 2 * Xor(x \div 2, y \div 2)

IsPermOf(nn, s, m) ==
    /\ (\A x \in 0..nn : x # m => \E k \in 1..nn : s[k] = x)
    /\ (\A k \in 1..nn : s[k] # m)
    /\ (\A k1 \in 1..nn : \A k2 \in 1..nn : k1 < k2 => s[k1] # s[k2])

VARIABLES n, miss, a, i, result, pc
vars == <<n, miss, a, i, result, pc>>

RECURSIVE SumA(_)
SumA(k) == IF k > n THEN 0 ELSE a[k] + SumA(k + 1)

\* xor of a[k+1..n] and of the index values k..n (k elements processed)
RECURSIVE SufA(_), SufI(_)
SufA(k) == IF k >= n THEN 0 ELSE Xor(a[k + 1], SufA(k + 1))
SufI(k) == IF k > n THEN 0 ELSE Xor(k, SufI(k + 1))

Init ==
    \E nn \in 1..3 :   \* restrict to nn >= 1 to avoid Seq(0..0) enumeration
    \E mm \in 0..nn :
        /\ n = nn
        /\ miss = mm
        /\ a \in {f \in [1..nn -> 0..nn] : IsPermOf(nn, f, mm)}
        /\ i = 0
        /\ result = nn
        /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i < n
       THEN /\ result' = Xor(result, Xor(i, a[i + 1]))
            /\ i' = i + 1
            /\ UNCHANGED <<n, miss, a, pc>>
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<n, miss, a, i, result>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..3
    /\ miss \in 0..3
    /\ a \in Seq(0..3)
    /\ i \in 0..3
    /\ result \in 0..7
    /\ pc \in {"run", "done"}

\* processed pairs cancel: only the unprocessed suffix and miss remain
PrefixXor == result = Xor(Xor(n, miss), Xor(SufA(i), SufI(i)))

\* Same value as the oracle; under BadSum the wrong-max sum formula decides.
FinalCorrect ==
    pc = "done" =>
        IF BadSum
        THEN ((n - 1) * n) \div 2 - SumA(1) = miss
        ELSE result = miss

\* The counter never passes the end of the list.
Bounded == i <= n

Terminates == <>(pc = "done")
=============================================================================
