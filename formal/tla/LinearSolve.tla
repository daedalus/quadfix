----------------------------- MODULE LinearSolve -----------------------------
(***************************************************************************)
(* solve_gauss_jordan from library.toml (exact-int path) as a state        *)
(* machine, checked against the `linear_solve` specification              *)
(* (oracle_linear_solve: Cramer's rule, x_i = det A_i / det A, "singular"  *)
(* when det A = 0) on every n x n system over Vals, n <= MaxN.             *)
(*                                                                         *)
(*   M = [A | b]                                                           *)
(*   for k in 1..n:                                   # one step per column *)
(*       p = first row >= k with M[p][k] /= 0; none: return None          *)
(*       swap rows k, p                                                    *)
(*       every row i /= k: M[i][j] = (M[i][j] * M[k][k]                    *)
(*                                    - M[i][k] * M[k][j]) \div prev, j > k *)
(*           M[i][k] = 0; a finished row (i < k) scales its diagonal       *)
(*       prev = M[k][k]                                                    *)
(*   x_i = M[i][n + 1] / M[i][i]                                           *)
(*                                                                         *)
(* The guarded Cramer's rule (non-int cells, a non-square A) and its      *)
(* unrolled form below 2 x 2 are checked in Python. A fraction             *)
(* x_i = u / v is checked as u * det A = det A_i * v.                    *)
(*                                                                         *)
(* Search = TRUE is solve_gauss_jordan. Search = FALSE is                  *)
(* solve_zero_pivot_decoy: a zero pivot is read as singular, no swap.     *)
(* TLC should report a violation (LinearSolve_decoy.cfg), e.g.             *)
(* <<<<0, 1>>, <<1, 0>>>> with b = <<1, 1>> reads as singular.             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Search

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..1

Systems(n) == [1..n -> [1..n -> Vals]] \X [1..n -> Vals]
Inputs == UNION { Systems(n) : n \in 0..MaxN }

VARIABLES A, b, M, k, prev, result
vars == <<A, b, M, k, prev, result>>

N == Len(A)

Minor(X, j) ==
    [r \in 1..(Len(X) - 1) |-> [c \in 1..(Len(X) - 1) |-> X[r + 1][IF c < j THEN c ELSE c + 1]]]

\* det by cofactor expansion along the first row
RECURSIVE Det(_), Cof(_, _)
Cof(X, j) ==
    IF j = 0 THEN 0
    ELSE Cof(X, j - 1) + (IF j % 2 = 1 THEN 1 ELSE -1) * X[1][j] * Det(Minor(X, j))
Det(X) == IF Len(X) = 0 THEN 1 ELSE Cof(X, Len(X))

\* A with column i replaced by b (Cramer's rule)
Col(i) == [r \in 1..N |-> [c \in 1..N |-> IF c = i THEN b[r] ELSE A[r][c]]]

Swap(X, i, j) == [X EXCEPT ![i] = X[j], ![j] = X[i]]

Init ==
    /\ \E s \in Inputs : A = s[1] /\ b = s[2]
    /\ M = [r \in 1..N |-> [c \in 1..(N + 1) |-> IF c <= N THEN A[r][c] ELSE b[r]]]
    /\ k = 1
    /\ prev = 1
    /\ result = "none"

\* every row but k: the 2 x 2 minor ratios right of column k, column k cleared
Clear(S) ==
    [i \in 1..N |-> [j \in 1..(N + 1) |->
        IF i = k THEN S[i][j]
        ELSE IF j = k THEN 0
        ELSE IF j > k THEN (S[i][j] * S[k][k] - S[i][k] * S[k][j]) \div prev
        ELSE IF j = i THEN (S[i][i] * S[k][k]) \div prev
        ELSE S[i][j]]]

Eliminate ==
    /\ result = "none"
    /\ k <= N
    /\ LET rows == IF Search THEN {r \in k..N : M[r][k] /= 0}
                   ELSE IF M[k][k] /= 0 THEN {k} ELSE {}
       IN IF rows = {} THEN
              /\ result' = "singular"
              /\ UNCHANGED <<A, b, M, k, prev>>
          ELSE
              LET p == CHOOSE r \in rows : \A s \in rows : r <= s
                  S == Swap(M, k, p)
              IN /\ M' = Clear(S)
                 /\ prev' = S[k][k]
                 /\ k' = k + 1
                 /\ UNCHANGED <<A, b, result>>

Finish ==
    /\ result = "none"
    /\ k > N
    /\ result' = "solved"
    /\ UNCHANGED <<A, b, M, k, prev>>

Done == result /= "none" /\ UNCHANGED vars

Next == Eliminate \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Eliminate \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ k \in 1..(MaxN + 1)
    /\ prev /= 0
    /\ result \in {"none", "singular", "solved"}

\* finished rows: diagonal = the last pivot, zeros elsewhere in finished columns
FinishedRows ==
    \A i, j \in 1..(k - 1) : M[i][j] = IF i = j THEN prev ELSE 0

FinalCorrect ==
    /\ result = "singular" => Det(A) = 0
    /\ result = "solved" =>
           /\ Det(A) /= 0
           /\ \A i \in 1..N : M[i][N + 1] * Det(A) = Det(Col(i)) * M[i][i]

Terminates == <>(result /= "none")
=============================================================================
