----------------------- MODULE SquareDigitChainCount -----------------------
(***************************************************************************)
(* sdc_digit_dp as a state machine: one transition per digit of limit      *)
(* (most significant first) adds, for each smaller digit d, the free-digit *)
(* counts shifted by prefix + d^2; a last transition runs each sum's chain *)
(* once. Checked against the oracle (the starts below limit whose chain    *)
(* reaches 89) for every limit in 0..MaxL. The under-40 scan is a speed    *)
(* rule and is not modelled.                                               *)
(* Mode = "firstrepeat" is sdc_firstrepeat_decoy (tests the first repeated *)
(* value), Mode = "inclusive" sdc_inclusive_decoy (limit itself counted):  *)
(* TLC should report a violation of FinalCorrect.                          *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxL, Width, Mode

\* the digit-square sum, and where its chain ends (1 or 89's cycle)
RECURSIVE Dsq(_)
Dsq(x) == IF x = 0 THEN 0 ELSE (x % 10) * (x % 10) + Dsq(x \div 10)

RECURSIVE Terminal(_)
Terminal(x) == IF x = 1 \/ x = 89 THEN x ELSE Terminal(Dsq(x))

\* Euler 74's loop: stop at the first value seen twice and report it
RECURSIVE FirstRepeat(_, _)
FirstRepeat(x, seen) == IF x \in seen THEN x ELSE FirstRepeat(Dsq(x), seen \cup {x})

Ends89(s) == IF Mode = "firstrepeat" THEN FirstRepeat(s, {}) = 89 ELSE Terminal(s) = 89

Oracle(limit) == Cardinality({n \in 1..(limit - 1) : Terminal(n) = 89})

RECURSIVE Pow10(_)
Pow10(k) == IF k = 0 THEN 1 ELSE 10 * Pow10(k - 1)

\* limit's digits, zero-padded to Width, most significant first
Digit(limit, i) == (limit \div Pow10(Width - i)) % 10

MaxSum == 81 * Width
Sums == 0..MaxSum

\* how many strings of k digits have square sum s
RECURSIVE SqSum(_, _)
SqSum(f, j) == IF j = 0 THEN 0 ELSE f[j] * f[j] + SqSum(f, j - 1)
FreeCount(k, s) == Cardinality({f \in [1..k -> 0..9] : SqSum(f, k) = s})

RECURSIVE SumOver(_, _)
SumOver(set, c) == IF set = {} THEN 0
    ELSE LET x == CHOOSE y \in set : TRUE IN c[x] + SumOver(set \ {x}, c)

\* the sum of c[s] over lo..hi where Ends89(s), split in halves: depth log(hi - lo)
RECURSIVE SumEnds89(_, _, _)
SumEnds89(lo, hi, c) ==
    IF lo > hi THEN 0
    ELSE IF lo = hi THEN (IF Ends89(lo) THEN c[lo] ELSE 0)
    ELSE LET mid == (lo + hi) \div 2 IN SumEnds89(lo, mid, c) + SumEnds89(mid + 1, hi, c)

VARIABLES limit, i, prefix, counts, out, pc
vars == <<limit, i, prefix, counts, out, pc>>

Init ==
    /\ limit \in 0..MaxL
    /\ i = 1
    /\ prefix = 0
    /\ counts = [s \in Sums |-> 0]
    /\ out = 0
    /\ pc = IF limit <= 2 THEN "sum" ELSE "digit"

\* digit i of limit: every smaller digit d, then free digits for the rest
DigitStep ==
    /\ pc = "digit"
    /\ IF i <= Width
       THEN LET top == Digit(limit, i)
                rest == Width - i
            IN /\ counts' = [s \in Sums |-> counts[s] + SumOver({d \in 0..9 : d < top},
                        [d \in 0..9 |-> IF s - prefix - d * d >= 0
                                        THEN FreeCount(rest, s - prefix - d * d) ELSE 0])]
               /\ prefix' = prefix + top * top
               /\ i' = i + 1
               /\ UNCHANGED <<out, pc>>
       ELSE /\ counts' = IF Mode = "inclusive" THEN [counts EXCEPT ![prefix] = @ + 1] ELSE counts
            /\ pc' = "sum"
            /\ UNCHANGED <<prefix, i, out>>
    /\ UNCHANGED limit

\* each sum's chain once (sum 0 is n = 0, never a start)
SumStep ==
    /\ pc = "sum"
    /\ out' = IF limit <= 2 THEN 0 ELSE SumEnds89(1, MaxSum, counts)
    /\ pc' = "done"
    /\ UNCHANGED <<limit, i, prefix, counts>>

Finish == pc = "done" /\ UNCHANGED vars

Next == DigitStep \/ SumStep \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(DigitStep \/ SumStep)

-----------------------------------------------------------------------------
TypeOK ==
    /\ limit \in 0..MaxL
    /\ i \in 1..(Width + 1)
    /\ pc \in {"digit", "sum", "done"}

\* after i - 1 digits: the counts are those of the numbers below limit's first
\* i - 1 digits followed by zeros, and prefix is those digits' square sum
Hi == (limit \div Pow10(Width - i + 1)) * Pow10(Width - i + 1)
Inv == pc = "digit" =>
    /\ \A s \in Sums : counts[s] = Cardinality({n \in 0..(Hi - 1) : Dsq(n) = s})
    /\ prefix = Dsq(limit \div Pow10(Width - i + 1))

FinalCorrect == pc = "done" => out = Oracle(limit)

Terminates == <>(pc = "done")
=============================================================================
