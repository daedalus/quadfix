----------------------------- MODULE BandedSolve -----------------------------
(***************************************************************************)
(* band_elimination from library.toml (plain finite path) as a state      *)
(* machine, checked against the `banded_solve` specification              *)
(* (oracle_banded_solve: dense Gaussian elimination without pivoting in   *)
(* floats) for every n <= MaxN and every pattern of zero entries off the  *)
(* diagonal of A and in the right side d.                                  *)
(*                                                                         *)
(* Floats are not modelled as numbers: a value is the term of operations   *)
(* that computed it. Equal terms are the same operations in the same       *)
(* order, so the same rounding. The only facts used are those of finite    *)
(* floats: x * 0 = 0, x - 0 = x and 0 / p = 0 for p /= 0 (up to the sign of *)
(* a zero, -0.0 == 0.0). band_elimination takes the dense form below 16   *)
(* rows, on a wide band, a zero pivot or a non-finite step; that path is   *)
(* checked in Python.                                                      *)
(*                                                                         *)
(*   p, q = bandwidths below and above the diagonal                        *)
(*   for i in 1..n: for k in i+1..min(i+p, n):        # one row step       *)
(*       f = M[k][i] / M[i][i]                                             *)
(*       M[k][j] -= f * M[i][j] for j in i..min(i+q, n); r[k] -= f * r[i]  *)
(*   for i in n..1:                                   # back, one row      *)
(*       x[i] = (r[i] - sum M[i][j] x[j], j in i+1..min(i+q, n)) / M[i][i] *)
(*                                                                         *)
(* Form = "band" is band_elimination. Form = "lower" is                    *)
(* band_lower_width_decoy (p bounds the columns too). TLC should report a *)
(* violation (BandedSolve_decoy.cfg), e.g. n = 2, A[1][2] /= 0, p = 0.    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Form

\* terms: <<operation, index, left, right>>
Zero == <<"zero", 0, <<>>, <<>>>>
Leaf(name, i) == <<name, i, <<>>, <<>>>>
Mul(x, y) == IF x = Zero \/ y = Zero THEN Zero ELSE <<"mul", 0, x, y>>
Sub(x, y) == IF y = Zero THEN x ELSE <<"sub", 0, x, y>>
Div(x, y) == IF x = Zero THEN Zero ELSE <<"div", 0, x, y>>

Min(u, v) == IF u < v THEN u ELSE v
Max(S) == CHOOSE m \in S : \A s \in S : s <= m

\* A: a symbol on the diagonal, a symbol or an exact zero elsewhere
Matrices(n) ==
    { [i \in 1..n |-> [j \in 1..n |-> IF i = j \/ z[<<i, j>>] THEN Leaf("A", 10 * i + j) ELSE Zero]] :
        z \in [(1..n) \X (1..n) -> BOOLEAN] }
Rhs(n) == { [i \in 1..n |-> IF z[i] THEN Leaf("d", i) ELSE Zero] : z \in [1..n -> BOOLEAN] }

VARIABLES n, A, d, M, r, x, i, k, phase
vars == <<n, A, d, M, r, x, i, k, phase>>

\* bandwidths of A, as the row scan finds them
P == Max({0} \cup {w \in 0..n : \E u, v \in 1..n : u - v = w /\ A[u][v] /= Zero})
Q == Max({0} \cup {w \in 0..n : \E u, v \in 1..n : v - u = w /\ A[u][v] /= Zero})
\* the column bound: q, or the decoy's p
W == IF Form = "band" THEN Q ELSE P

\* ---- the specification: dense elimination on the n x n matrix ----------
\* row kk minus f times row ii, f = M[kk][ii] / M[ii][ii], columns ii..hi
RowStep(st, ii, kk, hi) ==
    LET Mx == st[1]
        f == Div(Mx[kk][ii], Mx[ii][ii])
    IN << [Mx EXCEPT ![kk] = [j \in 1..n |-> IF ii <= j /\ j <= hi THEN Sub(Mx[kk][j], Mul(f, Mx[ii][j])) ELSE Mx[kk][j]]],
          [st[2] EXCEPT ![kk] = Sub(st[2][kk], Mul(f, st[2][ii]))] >>

RECURSIVE Elim(_, _, _)
Elim(st, ii, kk) ==
    IF ii > n THEN st
    ELSE IF kk > n THEN Elim(st, ii + 1, ii + 2)
    ELSE Elim(RowStep(st, ii, kk, n), ii, kk + 1)

Dense == Elim(<<A, d>>, 1, 2)
DM == Dense[1]
DR == Dense[2]

\* s minus Mx[ii][j] * y[j] for j = lo..hi, in order
RECURSIVE RowSum(_, _, _, _, _, _)
RowSum(Mx, y, ii, j, hi, s) == IF j > hi THEN s ELSE RowSum(Mx, y, ii, j + 1, hi, Sub(s, Mul(Mx[ii][j], y[j])))

RECURSIVE Back(_, _)
Back(y, ii) == IF ii = 0 THEN y ELSE Back([y EXCEPT ![ii] = Div(RowSum(DM, y, ii, ii + 1, n, DR[ii]), DM[ii][ii])], ii - 1)

DX == Back([j \in 1..n |-> Zero], n)

\* ---- the replacement ----------------------------------------------------
Init ==
    /\ n \in 0..MaxN
    /\ A \in Matrices(n)
    /\ d \in Rhs(n)
    /\ M = A
    /\ r = d
    /\ x = [j \in 1..n |-> Zero]
    /\ i = 1
    /\ k = 2
    /\ phase = "forward"

\* one row step inside the band: rows i+1..i+p, columns i..i+W
Forward ==
    /\ phase = "forward"
    /\ IF i > n
       THEN /\ phase' = "back"
            /\ i' = n
            /\ UNCHANGED <<M, r, k>>
       ELSE IF k > Min(i + P, n)
       THEN /\ i' = i + 1
            /\ k' = i + 2
            /\ UNCHANGED <<M, r, phase>>
       ELSE LET st == RowStep(<<M, r>>, i, k, Min(i + W, n)) IN
            /\ M' = st[1]
            /\ r' = st[2]
            /\ k' = k + 1
            /\ UNCHANGED <<i, phase>>
    /\ UNCHANGED <<n, A, d, x>>

\* back substitution, one row per step from n down, W terms per row
Backward ==
    /\ phase = "back"
    /\ IF i >= 1
       THEN /\ x' = [x EXCEPT ![i] = Div(RowSum(M, x, i, i + 1, Min(i + W, n), r[i]), M[i][i])]
            /\ i' = i - 1
            /\ UNCHANGED phase
       ELSE /\ phase' = "done"
            /\ UNCHANGED <<x, i>>
    /\ UNCHANGED <<n, A, d, M, r, k>>

Done == phase = "done" /\ UNCHANGED vars

Next == Forward \/ Backward \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Forward \/ Backward)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 0..(MaxN + 1)
    /\ k \in 2..(MaxN + 2)
    /\ phase \in {"forward", "back", "done"}

\* no pivoting keeps the fill inside the band: dense cells right of it stay 0
FillInBand == \A u, v \in 1..n : v - u > Q => DM[u][v] = Zero

\* at pivot i, rows 1..i are final: their band cells and right side are dense's
RowsMatchDense ==
    (Form = "band" /\ phase = "forward") =>
        \A u \in 1..Min(i, n) : r[u] = DR[u] /\ \A v \in u..Min(u + Q, n) : M[u][v] = DM[u][v]

\* the rows back-substituted so far are the dense solution's
BackMatchesDense ==
    (Form = "band" /\ phase = "back") => \A j \in (i + 1)..n : x[j] = DX[j]

FinalCorrect == phase = "done" => x = DX

Terminates == <>(phase = "done")
=============================================================================
