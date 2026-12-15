---------------------- MODULE InverseBurrowsWheeler --------------------------
(***************************************************************************)
(* ibwt_lf from library.toml as the LF walk, checked against the textbook   *)
(* table reconstruction for the BWT of every binary string s of length     *)
(* <= MaxLen.                                                              *)
(*                                                                         *)
(*   t = the BWT of s (the rotation-sort oracle below)                      *)
(*   rank[i] = the rank of t[i] among the characters of t (its LF target)   *)
(*   row = 0; out = <>                                                      *)
(*   repeat n times: out = out \o <<t[row]>>; row = rank[row]              *)
(*   result = reverse(out)                                                  *)
(*                                                                         *)
(* Only a real BWT has a unique preimage up to rotation: for an arbitrary  *)
(* t the walk and the table rebuild disagree (t = "101" is no BWT). The    *)
(* preimages of t are the rotations of one string, so the inverse is       *)
(* canonical only up to rotation: the walk from row 0 returns the smallest *)
(* rotation (the naive table rebuild's first row).                         *)
(*                                                                         *)
(* LastRow = 1 is ibwt_last_row_decoy (start at the last row): for a       *)
(* periodic s that returns another rotation. TLC should report a violation *)
(* (InverseBurrowsWheeler_decoy.cfg): s = <<1, 0, 1, 0>> gives <<1, 0, 1, 0>>*)
(* instead of <<0, 1, 0, 1>>.                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, LastRow

VARIABLES s, t, expected, n, rank, row, out, pc
vars == <<s, t, expected, n, rank, row, out, pc>>

\* character of rotation i at 0-based offset u, cyclically
R(i, u) == s[((i - 1 + u) % n) + 1]

\* rotation i sorts before rotation j by their first L characters only
\* (no index tiebreak: tied rotations keep equal ranks)
RotCharLess(i, j, L) ==
    \E u \in 0..(L - 1) :
        /\ \A v \in 0..(u - 1) : R(i, v) = R(j, v)
        /\ R(i, u) < R(j, u)

\* the total rotation order: equal rotations fall back to the start index
RotLess(i, j, L) ==
    RotCharLess(i, j, L)
    \/ (\A v \in 0..(L - 1) : R(i, v) = R(j, v) /\ i < j)

\* the oracle: rotation starts in (rotation, index) order, last column read
OracleOrder ==
    [p \in 1..n |-> CHOOSE i \in 1..n :
        Cardinality({j \in 1..n : RotLess(j, i, n)}) = p - 1]

OracleBWT == [p \in 1..n |-> s[IF OracleOrder[p] = 1 THEN n ELSE OracleOrder[p] - 1]]

\* the LF mapping: the i-th occurrence of t[i] maps to its rank in sorted order
RankOf(i) ==
    Cardinality({j \in 1..n : t[j] < t[i]}) + Cardinality({j \in 1..i - 1 : t[j] = t[i]}) + 1

\* the oracle for the inverse: rebuild the sorted rotation table row by row
\* (the textbook inverse, a different algorithm from the walk)
LexLess(x, y) ==
    \E j \in 1..Len(x) : /\ \A u \in 1..j - 1 : x[u] = y[u]
                         /\ x[j] < y[j]

SortedRows(rows) ==
    LET order ==
            [p \in 1..Len(rows) |-> CHOOSE r \in 1..Len(rows) :
                Cardinality({q \in 1..Len(rows) :
                    LexLess(rows[q], rows[r]) \/ (rows[q] = rows[r] /\ q < r)}) = p - 1]
    IN [p \in 1..Len(rows) |-> rows[order[p]]]

RECURSIVE Table(_, _)
Table(seq, k) ==
    IF k = 0
    THEN [q \in 1..Len(seq) |-> <<>>]
    ELSE SortedRows([q \in 1..Len(seq) |-> <<seq[q]>> \o Table(seq, k - 1)[q]])

\* the walk emits the oracle backwards
OracleRev(seq, m) ==
    LET table == Table(seq, m)
        inverse == table[1]
    IN [p \in 1..m |-> inverse[m - p + 1]]

Init ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ t = OracleBWT
    /\ expected = OracleRev(t, n)
    /\ rank = [i \in 1..n |-> RankOf(i)]
    /\ row = IF LastRow = 1 /\ n > 0 THEN n ELSE 1
    /\ out = <<>>
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ Len(out) < n
    /\ out' = out \o <<t[row]>>
    /\ row' = rank[row]
    /\ UNCHANGED <<s, t, expected, n, rank, pc>>

Finish ==
    /\ pc = "loop"
    /\ Len(out) = n
    /\ pc' = "done"
    /\ UNCHANGED <<s, t, expected, n, rank, row, out>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxLen
    /\ s \in [1..n -> 0..1]
    /\ t \in [1..n -> 0..1]
    /\ rank \in [1..n -> 1..n]
    /\ row \in 1..MaxLen + 1
    /\ out \in [1..Len(out) -> 0..1]
    /\ pc \in {"loop", "done"}

\* the LF mapping is a bijection on the rows
LFPerm == Cardinality({rank[i] : i \in 1..n}) = n

\* every emitted character is the next one of the oracle read backwards: the
\* inductive invariant behind FinalCorrect
WalkPrefix == \A j \in 1..Len(out) : out[j] = expected[j]

\* Same result as the oracle.
FinalCorrect == pc = "done" => out = expected

Terminates == <>(pc = "done")
=============================================================================
