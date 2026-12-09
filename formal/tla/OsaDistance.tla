----------------------------- MODULE OsaDistance ---------------------------
(***************************************************************************)
(* osa_distance_dp from library.toml against the definition: optimal       *)
(* string alignment distance (Levenshtein plus adjacent transposition at  *)
(* cost 1, each substring edited at most once). OracleVal recurses over    *)
(* suffixes from the front; DpVal is the prefix recurrence from the        *)
(* library. Decoy = TRUE is osa_distance_lev_decoy: the same recurrence   *)
(* with the transposition term dropped.                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Decoy

Sab == <<0, 1>>
Sba == <<1, 0>>
Sca == <<2, 0>>
Sabc == <<0, 1, 2>>
Sacb == <<0, 2, 1>>
Sempty == <<>>
Saab == <<0, 0, 1>>
Sbaa == <<1, 0, 0>>

Instances ==
    {<<Sab, Sba>>, <<Sca, Sabc>>, <<Sabc, Sacb>>,
     <<Sempty, Sab>>, <<Sabc, Sabc>>, <<Saab, Sbaa>>}

MinOf(vals) == CHOOSE v \in vals : \A w \in vals : v <= w

RECURSIVE DistFwd(_, _, _, _)
DistFwd(s, t, i, j) ==
    IF i > Len(s)
    THEN Len(t) - j + 1
    ELSE IF j > Len(t)
         THEN Len(s) - i + 1
         ELSE LET diag == (IF s[i] = t[j] THEN DistFwd(s, t, i + 1, j + 1)
                           ELSE 1 + DistFwd(s, t, i + 1, j + 1))
                  transp == IF i < Len(s) /\ j < Len(t)
                               /\ s[i] = t[j + 1] /\ s[i + 1] = t[j]
                            THEN {1 + DistFwd(s, t, i + 2, j + 2)}
                            ELSE {}
              IN MinOf({1 + DistFwd(s, t, i + 1, j),
                        1 + DistFwd(s, t, i, j + 1), diag} \cup transp)

OracleVal(s, t) == DistFwd(s, t, 1, 1)

RECURSIVE DpDist(_, _, _, _)
DpDist(s, t, i, j) ==
    IF i = 0
    THEN j
    ELSE IF j = 0
         THEN i
         ELSE LET cost == IF s[i] = t[j] THEN 0 ELSE 1
                  transp == IF i > 1 /\ j > 1
                               /\ s[i] = t[j - 1] /\ s[i - 1] = t[j]
                            THEN {DpDist(s, t, i - 2, j - 2) + 1}
                            ELSE {}
              IN MinOf({DpDist(s, t, i - 1, j) + 1,
                        DpDist(s, t, i, j - 1) + 1,
                        DpDist(s, t, i - 1, j - 1) + cost} \cup transp)

RECURSIVE LevDist(_, _, _, _)
LevDist(s, t, i, j) ==
    IF i = 0
    THEN j
    ELSE IF j = 0
         THEN i
         ELSE LET cost == IF s[i] = t[j] THEN 0 ELSE 1
              IN MinOf({LevDist(s, t, i - 1, j) + 1,
                        LevDist(s, t, i, j - 1) + 1,
                        LevDist(s, t, i - 1, j - 1) + cost})

DpVal(s, t) == DpDist(s, t, Len(s), Len(t))
LevVal(s, t) == LevDist(s, t, Len(s), Len(t))
Computed(p) == IF Decoy THEN LevVal(p[1], p[2]) ELSE DpVal(p[1], p[2])

VARIABLES pair, result, done
vars == <<pair, result, done>>

Init ==
    /\ pair \in Instances
    /\ result = 0
    /\ done = FALSE

Finish ==
    /\ ~done
    /\ result' = Computed(pair)
    /\ done' = TRUE
    /\ UNCHANGED pair

AllDone == done /\ UNCHANGED vars

Next == Finish \/ AllDone
Spec == Init /\ [][Next]_vars /\ WF_vars(Finish)

TypeOK ==
    /\ pair \in Instances
    /\ result \in 0..16

\* Same distance as the suffix definition; under Decoy a transposition
\* (e.g. Sab -> Sba) costs 2 instead of 1.
FinalCorrect == done => result = OracleVal(pair[1], pair[2])

Terminates == <>(done)
=============================================================================
