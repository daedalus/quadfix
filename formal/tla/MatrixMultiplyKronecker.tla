---------------------- MODULE MatrixMultiplyKronecker ----------------------
(***************************************************************************)
(* The Kronecker-substitution form of matmul_kronecker from library.toml   *)
(* as a state machine, checked against the `matrix_multiply`               *)
(* specification (oracle_matrix_multiply) on every pair of n x n           *)
(* matrices over -1..2 for n <= MaxN.                                      *)
(*                                                                         *)
(*   s = la + lb + n.bit_length() + 1   # la, lb: max bit length in A, B   *)
(*   packed = [sum(v << (s * k) for k, v in enumerate(row)) for row in B]  *)
(*   for row in A:                                                         *)
(*       acc = sum(a * p for a, p in zip(row, packed) if a)                *)
(*       for _ in range(n):                                                *)
(*           v = acc & mask                # acc mod 2^s                   *)
(*           if v >= half: v -= 1 << s     # the signed slot               *)
(*           out.append(v); acc = (acc - v) >> s                           *)
(*                                                                         *)
(* A step is one row's accumulation (the sum runs in C), then one peeled   *)
(* slot. The packed form is modelled for every n: the library runs it      *)
(* from 16 rows with slots of at most 256 bits (below and above, the zip   *)
(* form, MatrixMultiply.tla, and Strassen, MatrixMultiplyStrassen.tla).    *)
(* Indices are 1-based, so slot k sits at bit s * (k - 1).                 *)
(*                                                                         *)
(* Short = FALSE is matmul_kronecker (MatrixMultiplyKronecker.cfg).        *)
(* Short = TRUE is matmul_kronecker_slot_decoy: s is the bit length of     *)
(* max|A| * max|B| * n, one bit short of the sign                          *)
(* (MatrixMultiplyKronecker_decoy.cfg).                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Short

Vals == -1..2  \* entries; -1 exercises the signed slots, 2 a two-bit width

Mats(n) == [1..n -> [1..n -> Vals]]
Inputs == UNION { Mats(n) \X Mats(n) : n \in 1..MaxN }

VARIABLES A, B, C, i, k, acc, summed
vars == <<A, B, C, i, k, acc, summed>>

n == Len(A)
Abs(x) == IF x < 0 THEN -x ELSE x

\* int.bit_length(): the smallest L with |x| < 2^L
BitLen(x) == CHOOSE L \in 0..64 : Abs(x) < 2^L /\ (L = 0 \/ 2^(L - 1) <= Abs(x))

MaxOf(X) == CHOOSE m \in X : \A y \in X : y <= m

Entries(M) == { M[r][c] : r, c \in 1..Len(M) }
MaxBits(M) == MaxOf({ BitLen(x) : x \in Entries(M) })
MaxAbs(M) == MaxOf({ Abs(x) : x \in Entries(M) })

S == IF Short THEN BitLen(MaxAbs(A) * MaxAbs(B) * n)
              ELSE MaxBits(A) + MaxBits(B) + BitLen(n) + 1
Base == 2^S
Half == 2^(S - 1)

RECURSIVE SumTo(_, _)
SumTo(f(_), m) == IF m = 0 THEN 0 ELSE SumTo(f, m - 1) + f(m)

\* row j of B as one int: slot c holds B[j][c]
Packed(j) == LET term(c) == B[j][c] * 2^(S * (c - 1)) IN SumTo(term, n)

\* oracle_matrix_multiply
Dot(r, c) == LET term(t) == A[r][t] * B[t][c] IN SumTo(term, n)

\* sum_j A[i][j] * packed[j]
RowSum(r) == LET term(j) == A[r][j] * Packed(j) IN SumTo(term, n)

Init ==
    /\ \E p \in Inputs : A = p[1] /\ B = p[2]
    /\ C = [r \in 1..Len(A) |-> [c \in 1..Len(A) |-> 0]]
    /\ i = 1
    /\ k = 1
    /\ acc = 0
    /\ summed = FALSE

Accumulate ==
    /\ i <= n /\ ~summed
    /\ acc' = RowSum(i)
    /\ summed' = TRUE
    /\ UNCHANGED <<A, B, C, i, k>>

\* v = acc & mask, signed; acc = (acc - v) >> s
Peel ==
    /\ i <= n /\ summed
    /\ LET low == acc % Base
           v == IF low >= Half THEN low - Base ELSE low
       IN /\ C' = [C EXCEPT ![i][k] = v]
          /\ acc' = (acc - v) \div Base
    /\ IF k < n THEN /\ k' = k + 1 /\ UNCHANGED <<i, summed>>
                ELSE /\ k' = 1 /\ i' = i + 1 /\ summed' = FALSE
    /\ UNCHANGED <<A, B>>

Done == i > n /\ UNCHANGED vars

Next == Accumulate \/ Peel \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Accumulate \/ Peel)

-----------------------------------------------------------------------------
TypeOK ==
    /\ <<A, B>> \in Inputs
    /\ i \in 1..(MaxN + 1)
    /\ k \in 1..MaxN
    /\ acc \in Int

\* every cell fits a signed slot: the width rule's claim
SlotFits == \A r, c \in 1..n : -Half <= Dot(r, c) /\ Dot(r, c) < Half

\* the slots still in acc are the row's remaining cells
RECURSIVE Rest(_, _, _)
Rest(r, c, m) == IF c > m THEN 0 ELSE Dot(r, c) + Base * Rest(r, c + 1, m)
AccHoldsRest == (i <= n /\ summed) => acc = Rest(i, k, n)

Before(r, c) == r < i \/ (r = i /\ c < k)

\* every cell peeled so far holds its dot product
DoneCells == \A r, c \in 1..n : Before(r, c) => C[r][c] = Dot(r, c)

FinalCorrect == i > n => \A r, c \in 1..n : C[r][c] = Dot(r, c)

Terminates == <>(i > n)
=============================================================================
