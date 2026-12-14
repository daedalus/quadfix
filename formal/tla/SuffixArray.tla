----------------------------- MODULE SuffixArray -----------------------------
(***************************************************************************)
(* suffix_array_doubling from library.toml as rank-refinement rounds,      *)
(* checked against the suffix_array specification (oracle_suffix_array)    *)
(* for every binary string of length <= MaxLen.                            *)
(*                                                                         *)
(*   rank = s[i] for every i, k = 1                                        *)
(*   while k < n:                                                          *)
(*       rank[i] = #{j : (rank[i], rank[i+k]) < (rank[j], rank[j+k])}      *)
(*                 (rank[i + k] is -1 when i + k is past the end: a        *)
(*                  shorter suffix that is a prefix of a longer one        *)
(*                  sorts first)                                           *)
(*       k = 2k                                                            *)
(*       break when all ranks are distinct                                 *)
(*   sa = the start indices ordered by the final rank, ties by index       *)
(*                                                                         *)
(* Cyclic = 1 reads the second rank cyclically ((i + k) mod n), which is   *)
(* suffix_array_cyclic_decoy: the shorter suffix loses its out-of-range    *)
(* edge. TLC should report a violation (SuffixArray_decoy.cfg): s = "100"  *)
(* returns [2, 3, 1], not [3, 2, 1].                                      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxLen, Cyclic

VARIABLES s, n, k, rank, pc
vars == <<s, n, k, rank, pc>>

\* character of suffix i at 0-based offset t; -1 past the end of the string
Chr(i, t) == IF i + t <= n THEN s[i + t] ELSE -1

\* suffix i sorts before suffix j by their first L characters
PrefixLess(i, j, L) ==
    \E t \in 0..(L - 1) :
        /\ \A u \in 0..(t - 1) : Chr(i, u) = Chr(j, u)
        /\ Chr(i, t) < Chr(j, t)

\* the second half of the 2k prefix: the rank of the suffix k places on, -1
\* past the end; Cyclic = 1 wraps around instead (the decoy)
Second(i, r, kk) ==
    IF Cyclic = 1
        THEN r[((i + kk - 1) % n) + 1]
        ELSE IF i + kk <= n THEN r[i + kk] ELSE -1

Key(i, r, kk) == <<r[i], Second(i, r, kk)>>

\* lexicographic order on a rank pair
PairLess(a, b) == a[1] < b[1] \/ (a[1] = b[1] /\ a[2] < b[2])

\* oracle_suffix_array: start indices of the suffixes in lexicographic order
\* (suffixes of one string differ in length, so no two of them are equal)
OracleSA ==
    [p \in 1..n |-> CHOOSE i \in 1..n :
        Cardinality({j \in 1..n : PrefixLess(j, i, n)}) = p - 1]

\* position of suffix i in the stable order: by rank, ties by the index
Pos(i) ==
    Cardinality({j \in 1..n : rank[j] < rank[i]})
    + Cardinality({j \in 1..(i - 1) : rank[j] = rank[i]})
    + 1

Result == [p \in 1..n |-> CHOOSE i \in 1..n : Pos(i) = p]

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

\* the loop left with k >= n: for the real algorithm every round that covers
\* the whole string leaves no ties, so this only ends all-distinct states too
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

\* the rank orders the first k characters of every suffix (the -1 padding
\* makes a shorter suffix that is a prefix of a longer one sort first)
PrefixOrdered ==
    \A i, j \in 1..n : rank[i] < rank[j] <=> PrefixLess(i, j, k)

\* Same result as the oracle.
FinalCorrect == pc = "done" => Result = OracleSA

Terminates == <>(pc = "done")
=============================================================================
\* suffix_array_doubling: all invariants and termination should hold.
CONSTANTS
    MaxLen = 8
    Cyclic = 0
SPECIFICATION Spec
INVARIANTS TypeOK PrefixOrdered FinalCorrect
PROPERTY Terminates
\* suffix_array_cyclic_decoy: expected to VIOLATE FinalCorrect (s = "00" returns [1, 2], not [2, 1]).
CONSTANTS
    MaxLen = 8
    Cyclic = 1
SPECIFICATION Spec
INVARIANT FinalCorrect
