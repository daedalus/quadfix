----------------------- MODULE DigitSumConstrained -----------------------
(***************************************************************************)
(* dsc_dp as a state machine: one transition per position. The state      *)
(* cts holds the number of valid prefixes ending in each digit pair; a     *)
(* transition moves every count to the pairs the next digit admits          *)
(* (a + b + c <= s). Checked against the oracle: the enumeration of every  *)
(* number with that many digits, every 3-digit window summed.               *)
(* Mode = "leading" is dsc_leadingzero_decoy (0 allowed as a first digit:   *)
(* (1, 0) answers 10, not 9) and Mode = "last" is dsc_lastwindow_decoy     *)
(* (the final position's window unchecked: (3, 0) answers 900, not 0):      *)
(* both should violate FinalCorrect.                                        *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxD, MaxS, Mode

Pairs == (0..9) \X (0..9)

\* the oracle: every number with d digits, every 3-digit window summed
WindowOK(num, dn, sb) ==
    \A i \in 1..(dn - 2) :
        LET dig(k) == (num \div (10 ^ (dn - k))) % 10
        IN dig(i) + dig(i + 1) + dig(i + 2) <= sb

Oracle(od, sb) ==
    Cardinality({num \in (10 ^ (od - 1))..(10 ^ od - 1) : WindowOK(num, od, sb)})

\* the table after one more position, window checked
RECURSIVE NewChecked(_, _, _, _, _)
NewChecked(tbl, sb, b, c, a) ==
    IF a > 9 THEN 0
    ELSE (IF a + b + c <= sb THEN tbl[<<a, b>>] ELSE 0) + NewChecked(tbl, sb, b, c, a + 1)

\* the last-window decoy's final position: every a admitted
RECURSIVE NewSkipped(_, _, _)
NewSkipped(tbl, b, a) ==
    IF a > 9 THEN 0 ELSE tbl[<<a, b>>] + NewSkipped(tbl, b, a + 1)

\* the total number of valid prefixes in the table
RECURSIVE Total(_, _)
Total(tbl, i) ==
    IF i > 100 THEN 0
    ELSE tbl[<<(i - 1) \div 10, (i - 1) % 10>>] + Total(tbl, i + 1)

VARIABLES d, s, pos, cts, pc
vars == <<d, s, pos, cts, pc>>

\* the initial table: the numbers of one digit (dd = 1), or the 2-digit
\* prefixes (dd >= 2); the leading-zero decoy admits 0 as a first digit
InitCts(dd) ==
    IF dd = 1
    THEN IF Mode = "leading"
         THEN [pair \in Pairs |-> IF pair[2] = 0 THEN 1 ELSE 0]
         ELSE [pair \in Pairs |-> IF pair[2] = 0 /\ pair[1] >= 1 THEN 1 ELSE 0]
    ELSE IF Mode = "leading"
         THEN [pair \in Pairs |-> 1]
         ELSE [pair \in Pairs |-> IF pair[1] >= 1 THEN 1 ELSE 0]

Init ==
    /\ d \in 1..MaxD
    /\ s \in 0..MaxS
    /\ pos = IF d = 1 THEN 1 ELSE 2
    /\ cts = InitCts(d)
    /\ pc = "walk"

\* one more position: extend every prefix by an admitted digit
Step ==
    /\ pc = "walk"
    /\ pos < d
    /\ cts' = [pair \in Pairs |->
         IF Mode = "last" /\ pos + 1 = d
         THEN NewSkipped(cts, pair[1], 0)
         ELSE NewChecked(cts, s, pair[1], pair[2], 0)]
    /\ pos' = pos + 1
    /\ UNCHANGED <<d, s, pc>>

Done ==
    /\ pc = "walk"
    /\ pos = d
    /\ pc' = "done"
    /\ UNCHANGED <<d, s, pos, cts>>

Finish == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Done)

TypeOK ==
    /\ pc \in {"walk", "done"}
    /\ pos \in 1..d
    /\ cts \in [Pairs -> Nat]

FinalCorrect == pc = "done" => Total(cts, 1) = Oracle(d, s)

Terminates == <>(pc = "done")
=============================================================================
