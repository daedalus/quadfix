-------------------------- MODULE MinPalindromeCuts -------------------------
(***************************************************************************)
(* min_palindrome_cuts_dp from library.toml against the definition: the    *)
(* minimum cuts partitioning the string into palindromes. OracleVal        *)
(* recurses over substrings; DpVal is the prefix recurrence over the       *)
(* palindrome table from the library. Decoy = TRUE is                      *)
(* min_palindrome_cuts_split_decoy: cut between unequal neighbours.        *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Decoy

Sabba == <<0, 1, 1, 0>>
Saab == <<0, 0, 1>>
Saba == <<0, 1, 0>>
Sabc == <<0, 1, 2>>
Sa == <<0>>
Saabb == <<0, 0, 1, 1>>
Sempty == <<>>

Instances == {Sabba, Saab, Saba, Sabc, Sa, Saabb, Sempty}

MinOf(vals) == CHOOSE v \in vals : \A w \in vals : v <= w

RECURSIVE IsPalStr(_, _, _)
IsPalStr(s, i, j) ==
    IF i >= j THEN TRUE ELSE s[i] = s[j] /\ IsPalStr(s, i + 1, j - 1)

RECURSIVE OracleCuts(_, _, _)
OracleCuts(s, i, j) ==
    IF i >= j \/ IsPalStr(s, i, j)
    THEN 0
    ELSE LET splits == {OracleCuts(s, i, k) + OracleCuts(s, k + 1, j) : k \in i..(j - 1)}
         IN 1 + MinOf(splits)

OracleVal(s) == IF Len(s) = 0 THEN 0 ELSE OracleCuts(s, 1, Len(s))

RECURSIVE PalTab(_, _, _)
PalTab(s, i, j) ==
    IF i = j
    THEN TRUE
    ELSE IF j = i + 1
         THEN s[i] = s[j]
         ELSE s[i] = s[j] /\ PalTab(s, i + 1, j - 1)

RECURSIVE PrefixCuts(_, _)
PrefixCuts(s, i) ==
    LET preds == {k \in 1..(i - 1) : PalTab(s, k + 1, i)}
        cands == {PrefixCuts(s, k) : k \in preds}
    IN IF PalTab(s, 1, i)
       THEN 0
       ELSE 1 + MinOf(cands)

DpVal(s) == IF Len(s) = 0 THEN 0 ELSE PrefixCuts(s, Len(s))

RECURSIVE AdjDiff(_, _)
AdjDiff(s, i) ==
    IF i >= Len(s)
    THEN 0
    ELSE (IF s[i] /= s[i + 1] THEN 1 ELSE 0) + AdjDiff(s, i + 1)

DecoyVal(s) == AdjDiff(s, 1)
Computed(s) == IF Decoy THEN DecoyVal(s) ELSE DpVal(s)

VARIABLES s, result, done
vars == <<s, result, done>>

Init ==
    /\ s \in Instances
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed(s)
    /\ done' = TRUE
    /\ UNCHANGED s

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ s \in Instances
    /\ result \in 0..16

\* Same cuts as the substring definition; under Decoy "abba" (Sabba)
\* gets 2 cuts instead of 0.
FinalCorrect == done => result = OracleVal(s)

Terminates == <>(done)
=============================================================================
