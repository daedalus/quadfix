--------------------------- MODULE TridiagonalSolve ---------------------------
(***************************************************************************)
(* tri_thomas from library.toml (plain finite path) as a state machine,    *)
(* checked against the `tridiagonal_solve` specification                  *)
(* (oracle_tridiagonal_solve: dense Gaussian elimination without pivoting *)
(* in floats) for every n <= MaxN and every pattern of zero entries in the *)
(* bands a, c and the right side d.                                        *)
(*                                                                         *)
(* Floats are not modelled as numbers: a value is the term of operations   *)
(* that computed it. Equal terms are the same operations in the same       *)
(* order, so the same rounding. The only facts used are those of finite    *)
(* floats: x * 0 = 0, x - 0 = x and 0 / p = 0 for p /= 0 (up to the sign of *)
(* a zero, -0.0 == 0.0). tri_thomas takes the dense form below 5 rows, on *)
(* a zero pivot or a non-finite step; that path is checked in Python.      *)
(*                                                                         *)
(*   for i in 1..n-1:                                 # forward, one row   *)
(*       m = a[i+1] / p[i]; p[i+1] = b[i+1] - m * c[i]                     *)
(*       r[i+1] = r[i+1] - m * r[i]                                        *)
(*   for i in n..1:                                   # back, one row      *)
(*       x[i] = (r[i] - c[i] * x[i+1]) / p[i]                              *)
(*                                                                         *)
(* Form = "thomas" is tri_thomas. Form = "textbook" is tri_textbook_decoy  *)
(* (c'[i] = c[i] / den, x[i] = d'[i] - c'[i] * x[i+1]): exact in reals,    *)
(* other operations in floats. TLC should report a violation              *)
(* (TridiagonalSolve_decoy.cfg), e.g. n = 1: d[1] / b[1] is the same, n = 2 *)
(* with c[1] /= 0 is not.                                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Form

\* terms: <<operation, index, left, right>>
Zero == <<"zero", 0, <<>>, <<>>>>
Leaf(band, i) == <<band, i, <<>>, <<>>>>
Mul(x, y) == IF x = Zero \/ y = Zero THEN Zero ELSE <<"mul", 0, x, y>>
Sub(x, y) == IF y = Zero THEN x ELSE <<"sub", 0, x, y>>
Div(x, y) == IF x = Zero THEN Zero ELSE <<"div", 0, x, y>>

\* a band entry is its symbol or an exact zero
Band(name, n, used(_)) ==
    { [i \in 1..n |-> IF used(i) /\ z[i] THEN Leaf(name, i) ELSE Zero] : z \in [1..n -> BOOLEAN] }

VARIABLES n, a, b, c, d, p, r, q, x, t, phase
vars == <<n, a, b, c, d, p, r, q, x, t, phase>>

\* ---- the specification: dense elimination on the n x n matrix ----------
Mat0 ==
    [i \in 1..n |-> [j \in 1..n |->
        IF i = j THEN b[i]
        ELSE IF j = i - 1 THEN a[i]
        ELSE IF j = i + 1 THEN c[i]
        ELSE Zero]]

\* row k minus f times row i, f = M[k][i] / M[i][i]
RowStep(st, i, k) ==
    LET M == st[1]
        f == Div(M[k][i], M[i][i])
    IN << [M EXCEPT ![k] = [j \in 1..n |-> IF j >= i THEN Sub(M[k][j], Mul(f, M[i][j])) ELSE M[k][j]]],
          [st[2] EXCEPT ![k] = Sub(st[2][k], Mul(f, st[2][i]))] >>

RECURSIVE Elim(_, _, _)
Elim(st, i, k) ==
    IF i > n THEN st
    ELSE IF k > n THEN Elim(st, i + 1, i + 2)
    ELSE Elim(RowStep(st, i, k), i, k + 1)

Dense == Elim(<<Mat0, d>>, 1, 2)
DM == Dense[1]
DR == Dense[2]

RECURSIVE RowSum(_, _, _, _)
RowSum(y, i, j, s) == IF j > n THEN s ELSE RowSum(y, i, j + 1, Sub(s, Mul(DM[i][j], y[j])))

RECURSIVE Back(_, _)
Back(y, i) == IF i = 0 THEN y ELSE Back([y EXCEPT ![i] = Div(RowSum(y, i, i + 1, DR[i]), DM[i][i])], i - 1)

DX == Back([i \in 1..n |-> Zero], n)

\* ---- the replacement ----------------------------------------------------
Init ==
    /\ n \in 0..MaxN
    /\ a \in Band("a", n, LAMBDA i : i > 1)
    /\ b = [i \in 1..n |-> Leaf("b", i)]
    /\ c \in Band("c", n, LAMBDA i : i < n)
    /\ d \in Band("d", n, LAMBDA i : TRUE)
    /\ p = b
    /\ r = d
    /\ q = [i \in 1..n |-> Zero]
    /\ x = [i \in 1..n |-> Zero]
    /\ t = 1
    /\ phase = "forward"

\* tri_thomas, forward: the dense k = t + 1 step on the bands
Forward ==
    /\ Form = "thomas"
    /\ phase = "forward"
    /\ IF t < n
       THEN LET m == Div(a[t + 1], p[t]) IN
            /\ p' = [p EXCEPT ![t + 1] = Sub(b[t + 1], Mul(m, c[t]))]
            /\ r' = [r EXCEPT ![t + 1] = Sub(r[t + 1], Mul(m, r[t]))]
            /\ t' = t + 1
            /\ UNCHANGED phase
       ELSE /\ t' = n
            /\ phase' = "back"
            /\ UNCHANGED <<p, r>>
    /\ UNCHANGED <<n, a, b, c, d, q, x>>

\* tri_textbook_decoy, forward: den, c' = c / den, d' = (d - a d'') / den
TextbookForward ==
    /\ Form = "textbook"
    /\ phase = "forward"
    /\ IF t <= n
       THEN LET den == Sub(b[t], IF t > 1 THEN Mul(a[t], q[t - 1]) ELSE Zero) IN
            /\ q' = [q EXCEPT ![t] = IF t < n THEN Div(c[t], den) ELSE Zero]
            /\ r' = [r EXCEPT ![t] = Div(Sub(d[t], IF t > 1 THEN Mul(a[t], r[t - 1]) ELSE Zero), den)]
            /\ t' = t + 1
            /\ UNCHANGED <<p, phase>>
       ELSE /\ t' = n
            /\ phase' = "back"
            /\ UNCHANGED <<p, q, r>>
    /\ UNCHANGED <<n, a, b, c, d, x>>

\* back substitution, one row per step from n down
Backward ==
    /\ phase = "back"
    /\ IF t >= 1
       THEN /\ x' = [x EXCEPT ![t] =
                   IF Form = "thomas"
                   THEN Div(IF t < n THEN Sub(r[t], Mul(c[t], x[t + 1])) ELSE r[t], p[t])
                   ELSE Sub(r[t], IF t < n THEN Mul(q[t], x[t + 1]) ELSE Zero)]
            /\ t' = t - 1
            /\ UNCHANGED phase
       ELSE /\ phase' = "done"
            /\ UNCHANGED <<x, t>>
    /\ UNCHANGED <<n, a, b, c, d, p, q, r>>

Done == phase = "done" /\ UNCHANGED vars

Next == Forward \/ TextbookForward \/ Backward \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Forward \/ TextbookForward \/ Backward)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ t \in 0..(MaxN + 1)
    /\ phase \in {"forward", "back", "done"}

\* the forward sweep's pivots and right side are the dense ones, rows 1..t
ForwardMatchesDense ==
    (Form = "thomas" /\ phase = "forward") =>
        \A j \in 1..t : j <= n => (p[j] = DM[j][j] /\ r[j] = DR[j])

\* the rows back-substituted so far are the dense solution's
BackMatchesDense ==
    (Form = "thomas" /\ phase = "back") => \A j \in (t + 1)..n : x[j] = DX[j]

FinalCorrect == phase = "done" => x = DX

Terminates == <>(phase = "done")
=============================================================================
