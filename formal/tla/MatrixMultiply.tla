--------------------------- MODULE MatrixMultiply ---------------------------
(***************************************************************************)
(* matmul_loop and matmul_zip from library.toml as state machines,         *)
(* checked against the `matrix_multiply` specification                     *)
(* (oracle_matrix_multiply: C[i][j] = sum over k of A[i][k] * B[k][j]) on  *)
(* every pair of n x n matrices over Vals for n <= MaxN.                   *)
(*                                                                         *)
(*   matmul_loop:                                                          *)
(*       C = [[0] * n for _ in range(n)]                                   *)
(*       for i, j, k in range(n) ** 3:  C[i][j] += A[i][k] * B[k][j]       *)
(*   matmul_zip:                                                           *)
(*       cols = list(zip(B[0], B[1], ...))     # the columns of B            *)
(*       C = [[sum(map(mul, row, col)) for col in cols] for row in A]      *)
(*                                                                         *)
(* Rows, columns and k are 1-based here. A loop step is one multiply-add;  *)
(* a zip step is one whole cell (the sum runs in C), over the columns of B *)
(* taken once in Init. The zip form is modelled for every n: the library   *)
(* runs it from 6 rows (below that, and for ragged or non-int input, the   *)
(* loop runs).                                                             *)
(*                                                                         *)
(* Form = "loop", Swap = FALSE, Short = FALSE is matmul_loop.              *)
(* Form = "zip" is matmul_zip (MatrixMultiply_zip.cfg).                    *)
(* Swap = TRUE is matmul_no_transpose_decoy: B[j][k] for B[k][j], so the   *)
(* rows of B act as columns (MatrixMultiply_decoy.cfg).                    *)
(* Short = TRUE is matmul_short_inner_decoy: k stops at n - 1              *)
(* (MatrixMultiply_short_decoy.cfg).                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxN, Form, Swap, Short

Mats(n) == [1..n -> [1..n -> Vals]]
Inputs == UNION { Mats(n) \X Mats(n) : n \in 1..MaxN }

VARIABLES A, B, cols, C, i, j, k
vars == <<A, B, cols, C, i, j, k>>

n == Len(A)

\* oracle_matrix_multiply: the sum of the first m terms of cell (r, c)
RECURSIVE Dot(_, _, _)
Dot(r, c, m) == IF m = 0 THEN 0 ELSE Dot(r, c, m - 1) + A[r][m] * B[m][c]

\* sum(map(mul, row, col)) over the columns of B taken once
RECURSIVE DotZip(_, _, _)
DotZip(r, c, m) == IF m = 0 THEN 0 ELSE DotZip(r, c, m - 1) + A[r][m] * cols[c][m]

Init ==
    /\ \E p \in Inputs : A = p[1] /\ B = p[2]
    /\ cols = [c \in 1..Len(A) |-> [t \in 1..Len(A) |-> B[t][c]]]
    /\ C = [r \in 1..Len(A) |-> [c \in 1..Len(A) |-> 0]]
    /\ i = 1
    /\ j = 1
    /\ k = 1

\* the next cell in row-major order; i = n + 1 is the end
NextCell ==
    IF j < n THEN /\ i' = i /\ j' = j + 1 ELSE /\ i' = i + 1 /\ j' = 1

KMax == IF Short THEN n - 1 ELSE n

\* C[i][j] += A[i][k] * B[k][j]: one multiply-add
Loop ==
    /\ Form = "loop"
    /\ i <= n
    /\ IF k <= KMax
          THEN /\ C' = [C EXCEPT ![i][j] = @ + A[i][k] * (IF Swap THEN B[j][k] ELSE B[k][j])]
               /\ k' = k + 1
               /\ UNCHANGED <<i, j>>
          ELSE /\ k' = 1
               /\ NextCell
               /\ UNCHANGED C
    /\ UNCHANGED <<A, B, cols>>

\* C[i][j] = sum(map(mul, row, col)): one cell
Zip ==
    /\ Form = "zip"
    /\ i <= n
    /\ C' = [C EXCEPT ![i][j] = DotZip(i, j, n)]
    /\ NextCell
    /\ UNCHANGED <<A, B, cols, k>>

Done == i > n /\ UNCHANGED vars

Next == Loop \/ Zip \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop \/ Zip)

-----------------------------------------------------------------------------
TypeOK ==
    /\ <<A, B>> \in Inputs
    /\ i \in 1..(MaxN + 1)
    /\ j \in 1..MaxN
    /\ k \in 1..(MaxN + 1)

Before(r, c) == r < i \/ (r = i /\ c < j)

\* every cell the walk has left holds its full dot product
DoneCells ==
    \A r, c \in 1..n : Before(r, c) => C[r][c] = Dot(r, c, n)

\* the loop form's running cell holds the first k - 1 terms
PartialSum ==
    (Form = "loop" /\ i <= n) => C[i][j] = Dot(i, j, k - 1)

FinalCorrect ==
    i > n => \A r, c \in 1..n : C[r][c] = Dot(r, c, n)

Terminates == <>(i > n)
=============================================================================
