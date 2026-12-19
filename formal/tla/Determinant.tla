----------------------------- MODULE Determinant -----------------------------
(***************************************************************************)
(* det_bareiss from library.toml (exact-int path) as a state machine,      *)
(* checked against the `determinant` specification (oracle_determinant,    *)
(* here by cofactor expansion) on every n x n matrix over Vals, n <= MaxN. *)
(*                                                                         *)
(*   for k in 1..n-1:                                 # one step per column *)
(*       p = first row >= k with M[p][k] /= 0; none: return 0              *)
(*       swap rows k, p (sign = -sign if p /= k)                           *)
(*       M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) \div prev       *)
(*       prev = M[k][k]                                                    *)
(*   return sign * M[n][n]                                                 *)
(*                                                                         *)
(* The guarded Leibniz sum (non-int cells, a non-square A) and its        *)
(* unrolled form below 3 x 3 are checked in Python.                        *)
(*                                                                         *)
(* Flip = TRUE is det_bareiss. Flip = FALSE is det_noswap_sign_decoy: a    *)
(* swap keeps the sign. TLC should report a violation                     *)
(* (Determinant_decoy.cfg), e.g. <<<<0, 1>>, <<1, 0>>>> gives 1, not -1.  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Flip

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..1

Mats(n) == [1..n -> [1..n -> Vals]]
Inputs == UNION { Mats(n) : n \in 0..MaxN }

VARIABLES A, M, k, sign, prev, done, result
vars == <<A, M, k, sign, prev, done, result>>

N == Len(A)

\* X without its first row and column j
Minor(X, j) ==
    [r \in 1..(Len(X) - 1) |-> [c \in 1..(Len(X) - 1) |-> X[r + 1][IF c < j THEN c ELSE c + 1]]]

\* the specification: det by cofactor expansion along the first row
RECURSIVE Det(_), Cof(_, _)
Cof(X, j) ==
    IF j = 0 THEN 0
    ELSE Cof(X, j - 1) + (IF j % 2 = 1 THEN 1 ELSE -1) * X[1][j] * Det(Minor(X, j))
Det(X) == IF Len(X) = 0 THEN 1 ELSE Cof(X, Len(X))

\* the trailing block rows/columns k..N
Trail(X, from) == [r \in 1..(N - from + 1) |-> [c \in 1..(N - from + 1) |-> X[r + from - 1][c + from - 1]]]

Swap(X, i, j) == [X EXCEPT ![i] = X[j], ![j] = X[i]]

Init ==
    /\ A \in Inputs
    /\ M = A
    /\ k = 1
    /\ sign = 1
    /\ prev = 1
    /\ done = FALSE
    /\ result = 0

\* one column: pivot search and swap, then every 2 x 2 minor ratio below row k
Eliminate ==
    /\ ~done
    /\ k < N
    /\ LET rows == {r \in k..N : M[r][k] /= 0} IN
       IF rows = {} THEN
           /\ done' = TRUE
           /\ result' = 0
           /\ UNCHANGED <<A, M, k, sign, prev>>
       ELSE
           LET p == CHOOSE r \in rows : \A s \in rows : r <= s
               S == Swap(M, k, p)
           IN /\ M' = [i \in 1..N |-> [j \in 1..N |->
                         IF i > k /\ j > k
                         THEN (S[i][j] * S[k][k] - S[i][k] * S[k][j]) \div prev
                         ELSE S[i][j]]]
              /\ sign' = IF p /= k /\ Flip THEN -sign ELSE sign
              /\ prev' = S[k][k]
              /\ k' = k + 1
              /\ UNCHANGED <<A, done, result>>

Finish ==
    /\ ~done
    /\ k >= N
    /\ done' = TRUE
    /\ result' = IF N = 0 THEN 1 ELSE sign * M[N][N]
    /\ UNCHANGED <<A, M, k, sign, prev>>

Done == done /\ UNCHANGED vars

Next == Eliminate \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Eliminate \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ A \in Inputs
    /\ k \in 1..(MaxN + 1)
    /\ sign \in {-1, 1}
    /\ prev /= 0

\* Bareiss: the trailing block's det is det A scaled by prev^(size - 1)
BareissInvariant ==
    (~done /\ k <= N) => sign * Det(Trail(M, k)) = Det(A) * prev ^ (N - k)

FinalCorrect == done => result = Det(A)

Terminates == <>done
=============================================================================
