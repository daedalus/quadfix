-------------------------- MODULE BurrowsWheeler -----------------------------
(***************************************************************************)
(* bwt_doubling from library.toml as rank-refinement rounds, checked       *)
(* against the burrows_wheeler_transform specification (the rotation-sort  *)
(* oracle below) for every binary string of length <= MaxLen.              *)
(*                                                                         *)
(*   rank = s[i] for every i, k = 1                                        *)
(*   while k < n:                                                          *)
(*       rank[i] = #{j : (rank[i], rank[(i + k) mod n]) <                  *)
(*                       (rank[j], rank[(j + k) mod n])}                   *)
(*       k = 2k; break when all ranks are distinct                         *)
(*   the order = the final rank, ties (periodic s) by the index            *)
(*   result = the character cyclically before each ordered start          *)
(*                                                                         *)
(* NoSentinel = 1 orders the plain suffixes instead of the rotations (no   *)
(* sentinel), which is bwt_suffix_order_decoy. TLC should report a         *)
(* violation (BurrowsWheeler_decoy.cfg): s = "100" gives "010", not "100". *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, NoSentinel

VARIABLES s, n, k, rank, pc
vars == <<s, n, k, rank, pc>>

\* character of rotation i at 0-based offset t, cyclically
R(i, t) == s[((i - 1 + t) % n) + 1]

\* rotation i sorts before rotation j by their first L characters only
\* (no index tiebreak: tied rotations keep equal ranks)
RotCharLess(i, j, L) ==
    \E t \in 0..(L - 1) :
        /\ \A u \in 0..(t - 1) : R(i, u) = R(j, u)
        /\ R(i, t) < R(j, t)

\* the total rotation order: equal rotations fall back to the start index
RotLess(i, j, L) ==
    RotCharLess(i, j, L)
    \/ (\A u \in 0..(L - 1) : R(i, u) = R(j, u) /\ i < j)

\* character of suffix i at 0-based offset t; -1 past the end of the string
Chr(i, t) == IF i + t <= n THEN s[i + t] ELSE -1

\* suffix i sorts before suffix j by their first L characters (the decoy order)
PrefixLess(i, j, L) ==
    \E t \in 0..(L - 1) :
        /\ \A u \in 0..(t - 1) : Chr(i, u) = Chr(j, u)
        /\ Chr(i, t) < Chr(j, t)

\* lexicographic order on a rank pair
PairLess(a, b) == a[1] < b[1] \/ (a[1] = b[1] /\ a[2] < b[2])

Key(i, r, kk) == <<r[i], r[((i + kk - 1) % n) + 1]>>

\* the oracle: rotation starts in (rotation, index) order, last column read
OracleOrder ==
    [p \in 1..n |-> CHOOSE i \in 1..n :
        Cardinality({j \in 1..n : RotLess(j, i, n)}) = p - 1]

OracleBWT == [p \in 1..n |-> s[IF OracleOrder[p] = 1 THEN n ELSE OracleOrder[p] - 1]]

\* the plain suffix order (the decoy)
SuffixOrder ==
    [p \in 1..n |-> CHOOSE i \in 1..n :
        Cardinality({j \in 1..n : PrefixLess(j, i, n)}) = p - 1]

\* the machine's order: the final rank, ties by index (the stable sorts)
Pos(i) ==
    Cardinality({j \in 1..n : rank[j] < rank[i]})
    + Cardinality({j \in 1..(i - 1) : rank[j] = rank[i]})
    + 1

StableOrder == [p \in 1..n |-> CHOOSE i \in 1..n : Pos(i) = p]

ResultOrder == IF NoSentinel = 1 THEN SuffixOrder ELSE StableOrder

Result == [p \in 1..n |-> s[IF ResultOrder[p] = 1 THEN n ELSE ResultOrder[p] - 1]]

Init ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ k = 1
    /\ rank = [i \in 1..n |-> s[i]]
    /\ pc = "loop"

\* one refinement round: the new rank is the count of smaller rank pairs
Round ==
    /\ pc = "loop"
    /\ k < n
    /\ rank' = [i \in 1..n |-> Cardinality({j \in 1..n : PairLess(Key(j, rank, k), Key(i, rank, k))})]
    /\ k' = 2 * k
    /\ pc' = IF \A i, j \in 1..n : i # j => rank'[i] # rank'[j] THEN "done" ELSE "loop"
    /\ UNCHANGED <<s, n>>

\* periodic strings never refine: the loop leaves at k >= n, ties by index
Exit ==
    /\ pc = "loop"
    /\ k >= n
    /\ pc' = "done"
    /\ UNCHANGED <<s, n, k, rank>>

Done == pc = "done" /\ UNCHANGED vars

Next == Round \/ Exit \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Round \/ Exit)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ k \in 1..(2 * MaxLen)
    /\ rank \in [1..n -> 0..n]
    /\ pc \in {"loop", "done"}

\* the rank orders the first k characters of every rotation (tied rotations
\* keep equal ranks; the index tiebreak lives in the stable order)
PrefixOrdered ==
    \A i, j \in 1..n : rank[i] < rank[j] <=> RotCharLess(i, j, k)

\* Same result as the oracle.
FinalCorrect == pc = "done" => Result = OracleBWT

Terminates == <>(pc = "done")
=============================================================================
