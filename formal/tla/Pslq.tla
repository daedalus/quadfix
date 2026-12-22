------------------------------ MODULE Pslq ------------------------------
(***************************************************************************)
(* relation_pslq from library.toml as a state machine, checked against the  *)
(* `pslq` specification: the exact reduction loop keeps a unimodular B with *)
(* z = B x, retires a row when its z reaches 0, and the retired rows span   *)
(* the kernel of x.                                                         *)
(*                                                                          *)
(*   z = x; B = I; active = 1..N; done = {}                                  *)
(*   while |active| > 1:                                                     *)
(*       i, j = the two largest |z| among active (i largest)                *)
(*       q = z[i] div z[j]                                                   *)
(*       z[i] -= q z[j];  B[i] -= q B[j]                                      *)
(*       if some z[i] == 0: retire i                                          *)
(*                                                                          *)
(* MatrixOK is the invariant the incremental updates must keep: z is        *)
(* exactly B times x. FinalCorrect says the retired rows are relations and  *)
(* there are N - 1 of them, so they span the rank N - 1 kernel.             *)
(*                                                                          *)
(* Update = "B" forgets the z update (a stale-z rewrite): MatrixOK fails    *)
(* as soon as one reduction runs (Pslq_decoy.cfg).                           *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Bound, Update

X == <<6, 10, 15>>
N == Len(X)

Abs(v) == IF v < 0 THEN -v ELSE v

RECURSIVE RangeSum(_, _, _)
RangeSum(f, lo, hi) == IF lo > hi THEN 0 ELSE f[lo] + RangeSum(f, lo + 1, hi)

Dot(row) == RangeSum([k \in 1..N |-> row[k] * X[k]], 1, N)

MatVec(M) == [i \in 1..N |-> Dot(M[i])]

RowSub(M, i, j, q) == [M EXCEPT ![i] = [k \in 1..N |-> M[i][k] - q * M[j][k]]]

VARIABLES B, z, active, done, pc
vars == <<B, z, active, done, pc>>

Init ==
    /\ B = [i \in 1..N |-> [j \in 1..N |-> IF i = j THEN 1 ELSE 0]]
    /\ z = [i \in 1..N |-> X[i]]
    /\ active = 1..N
    /\ done = {}
    /\ pc = "reduce"

Top == CHOOSE i \in active : \A j \in active : Abs(z[i]) >= Abs(z[j])
Second == CHOOSE j \in active \ {Top} : \A k \in active \ {Top} : Abs(z[j]) >= Abs(z[k])

\* one reduction of the largest residual by the second largest
Reduce ==
    /\ pc = "reduce"
    /\ Cardinality(active) > 1
    /\ z[Second] # 0
    /\ LET i == Top
           j == Second
           q == z[i] \div z[j]
           z1 == z[i] - q * z[j]
       IN /\ z' = IF Update = "both" THEN [z EXCEPT ![i] = z1] ELSE z
          /\ B' = RowSub(B, i, j, q)
          /\ pc' = "reduce"
          /\ UNCHANGED <<active, done>>

\* a row whose residual is 0 is a relation: set it aside
Retire ==
    /\ pc = "reduce"
    /\ \E i \in active : z[i] = 0
    /\ LET i == CHOOSE i \in active : z[i] = 0
       IN /\ active' = active \ {i}
          /\ done' = done \cup {i}
          /\ UNCHANGED <<B, z>>
          /\ pc' = IF Cardinality(active') > 1 THEN "reduce" ELSE "done"

Done ==
    /\ pc = "done"
    /\ UNCHANGED vars

Next == Reduce \/ Retire \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
TypeOK ==
    /\ \A i, j \in 1..N : B[i][j] \in -Bound..Bound
    /\ \A i \in 1..N : z[i] \in -Bound..Bound
    /\ active \subseteq 1..N
    /\ done \subseteq 1..N
    /\ pc \in {"reduce", "done"}

\* the incremental updates keep the definition z = B x
MatrixOK == z = MatVec(B)

\* the retired rows are relations
Kernel == \A i \in done : Dot(B[i]) = 0

\* N - 1 independent relations span the rank N - 1 kernel of a nonzero x
FinalCorrect ==
    pc = "done" =>
        (/\ Cardinality(done) = N - 1
         /\ \A i \in done : Dot(B[i]) = 0)

Terminates == <>(pc = "done")

StateBound ==
    /\ \A i, j \in 1..N : B[i][j] \in -Bound..Bound
    /\ \A i \in 1..N : z[i] \in -Bound..Bound
=============================================================================
