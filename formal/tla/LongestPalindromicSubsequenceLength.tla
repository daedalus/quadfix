---------------- MODULE LongestPalindromicSubsequenceLength ----------------
(***************************************************************************)
(* longest_palindromic_subsequence_dp from library.toml against the        *)
(* definition: the length of the longest palindromic subsequence.          *)
(* OracleVal enumerates every subset of positions and keeps the longest    *)
(* palindromic subsequence; DpVal is the interval recurrence from the      *)
(* library. Decoy = TRUE is                                                *)
(* longest_palindromic_subsequence_substring_decoy: longest palindromic    *)
(* contiguous substring instead.                                           *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANT Decoy

Sbbbab == <<1, 1, 1, 0, 1>>
Saba == <<0, 1, 0>>
Sabba == <<0, 1, 1, 0>>
Sabc == <<0, 1, 2>>
Sa == <<0>>
Sempty == <<>>
Saab == <<0, 0, 1>>

Instances == {Sbbbab, Saba, Sabba, Sabc, Sa, Sempty, Saab}

MaxOf(vals) == CHOOSE v \in vals : \A w \in vals : w <= v

RECURSIVE IsPalStr(_, _, _)
IsPalStr(s, i, j) ==
    IF i >= j THEN TRUE ELSE s[i] = s[j] /\ IsPalStr(s, i + 1, j - 1)

RECURSIVE BuildSub(_, _, _)
BuildSub(s, i, T) ==
    IF i > Len(s)
    THEN <<>>
    ELSE IF i \in T
         THEN <<s[i]>> \o BuildSub(s, i + 1, T)
         ELSE BuildSub(s, i + 1, T)

PalSubseqs(s) ==
    LET subs == {T \in SUBSET (1..Len(s)) :
                     IsPalStr(BuildSub(s, 1, T), 1, Cardinality(T))}
    IN subs

OracleVal(s) ==
    MaxOf({Cardinality(T) : T \in PalSubseqs(s)})

RECURSIVE DpLen(_, _, _)
DpLen(s, i, j) ==
    IF i > j
    THEN 0
    ELSE IF i = j
         THEN 1
         ELSE IF s[i] = s[j]
              THEN 2 + DpLen(s, i + 1, j - 1)
              ELSE MaxOf({DpLen(s, i + 1, j), DpLen(s, i, j - 1)})

DpVal(s) == IF Len(s) = 0 THEN 0 ELSE DpLen(s, 1, Len(s))

RECURSIVE LongestSub(_, _, _)
LongestSub(s, i, j) ==
    IF i > j
    THEN 0
    ELSE IF IsPalStr(s, i, j)
         THEN j - i + 1
         ELSE MaxOf({LongestSub(s, i + 1, j), LongestSub(s, i, j - 1)})

DecoyVal(s) == IF Len(s) = 0 THEN 0 ELSE LongestSub(s, 1, Len(s))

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

\* Same length as the subset definition; under Decoy Sbbbab ("bbbab")
\* gets 3 (substring "bbb") instead of 4 (subsequence "bbbb").
FinalCorrect == done => result = OracleVal(s)

Terminates == <>(done)
=============================================================================
