----------------------- MODULE MatrixMultiplyStrassen -----------------------
(***************************************************************************)
(* One recursion level of matmul_strassen from library.toml as a state     *)
(* machine, checked against the `matrix_multiply` specification            *)
(* (oracle_matrix_multiply) on every pair of 2 x 2 matrices over -1..1.    *)
(*                                                                         *)
(*   xs, ys = quarters(A), quarters(B)           # blocks 11, 12, 21, 22   *)
(*   prods = [mul(combine(u, xs), combine(v, ys)) for u, v in zip(U, V)]   *)
(*   C_c = combine(w, prods) for w in the columns of W                     *)
(*                                                                         *)
(* combine(coeffs, blocks) = sum of c * block over the nonzero c. Blocks   *)
(* are 1 x 1 here: the step is the same for h x h blocks, because the      *)
(* Brent equations (invariant Brent) keep every product's A-side left of   *)
(* its B-side and so hold over the ring of h x h matrices too. The leaf,   *)
(* odd sizes and the 256-row gate run the zip form (MatrixMultiply.tla).   *)
(*                                                                         *)
(* A step is one product, then one C block. Indices are 1-based; a matrix  *)
(* is its four entries in row-major order.                                 *)
(*                                                                         *)
(* Flip = FALSE is matmul_strassen (MatrixMultiplyStrassen.cfg).           *)
(* Flip = TRUE is matmul_strassen_sign_decoy: U[6] = (1, 0, 1, 0), so      *)
(* m6 = (A21 + A11)(B11 + B12) (MatrixMultiplyStrassen_decoy.cfg).         *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Flip

Vals == -1..1  \* entries; -1 exposes a lost sign

Rank == 7
Blocks == 1..4

U == << <<1, 0, 0, 1>>, <<0, 0, 1, 1>>, <<1, 0, 0, 0>>, <<0, 0, 0, 1>>,
        <<1, 1, 0, 0>>, IF Flip THEN <<1, 0, 1, 0>> ELSE <<-1, 0, 1, 0>>,
        <<0, 1, 0, -1>> >>
V == << <<1, 0, 0, 1>>, <<1, 0, 0, 0>>, <<0, 1, 0, -1>>, <<-1, 0, 1, 0>>,
        <<0, 0, 0, 1>>, <<1, 1, 0, 0>>, <<0, 0, 1, 1>> >>
W == << <<1, 0, 0, 1>>, <<0, 0, 1, -1>>, <<0, 1, 0, 1>>, <<1, 0, 1, 0>>,
        <<-1, 1, 0, 0>>, <<0, 0, 0, 1>>, <<1, 0, 0, 0>> >>

\* row-major position of (i, j) in a 2 x 2 matrix, 0-based
Pos(i, j) == 2 * i + j + 1

\* the matrix product tensor: A_a * B_b adds to C_c
T(a, b, c) ==
    IF \E i, j, k \in 0..1 : a = Pos(i, j) /\ b = Pos(j, k) /\ c = Pos(i, k) THEN 1 ELSE 0

RECURSIVE SumR(_, _)
SumR(f(_), m) == IF m = 0 THEN 0 ELSE SumR(f, m - 1) + f(m)

\* sum over the four blocks of coeffs[b] * X[b]
Combine(coeffs, X) == coeffs[1] * X[1] + coeffs[2] * X[2] + coeffs[3] * X[3] + coeffs[4] * X[4]

Inputs == [Blocks -> Vals] \X [Blocks -> Vals]

VARIABLES A, B, m, C, r, c
vars == <<A, B, m, C, r, c>>

\* oracle_matrix_multiply: C[i][k] = sum over j of A[i][j] * B[j][k]
Oracle(i, k) == A[Pos(i, 0)] * B[Pos(0, k)] + A[Pos(i, 1)] * B[Pos(1, k)]
OracleAt(cc) == Oracle((cc - 1) \div 2, (cc - 1) % 2)

Init ==
    /\ \E p \in Inputs : A = p[1] /\ B = p[2]
    /\ m = [s \in 1..Rank |-> 0]
    /\ C = [d \in Blocks |-> 0]
    /\ r = 1
    /\ c = 1

\* prods[r] = combine(U[r], xs) * combine(V[r], ys)
Product ==
    /\ r <= Rank
    /\ m' = [m EXCEPT ![r] = Combine(U[r], A) * Combine(V[r], B)]
    /\ r' = r + 1
    /\ UNCHANGED <<A, B, C, c>>

\* C_c = combine(column c of W, prods)
Block ==
    /\ r > Rank
    /\ c <= 4
    /\ C' = [C EXCEPT ![c] = SumR(LAMBDA s : W[s][c] * m[s], Rank)]
    /\ c' = c + 1
    /\ UNCHANGED <<A, B, m, r>>

Done == r > Rank /\ c > 4 /\ UNCHANGED vars

Next == Product \/ Block \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Product \/ Block)

-----------------------------------------------------------------------------
TypeOK ==
    /\ <<A, B>> \in Inputs
    /\ r \in 1..(Rank + 1)
    /\ c \in 1..5

\* the table computes the product tensor (state-independent)
Brent ==
    \A a, b, cc \in Blocks :
        SumR(LAMBDA s : U[s][a] * V[s][b] * W[s][cc], Rank) = T(a, b, cc)

\* every product taken so far is its rank-one term
ProductsDone ==
    \A s \in 1..(r - 1) : m[s] = Combine(U[s], A) * Combine(V[s], B)

\* every C block written holds its dot product
BlocksDone ==
    \A d \in 1..(c - 1) : C[d] = OracleAt(d)

FinalCorrect ==
    c > 4 => \A d \in Blocks : C[d] = OracleAt(d)

Terminates == <>(c > 4)
=============================================================================
