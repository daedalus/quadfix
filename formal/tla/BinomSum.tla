------------------------------ MODULE BinomSum ------------------------------
(***************************************************************************)
(* The closed forms of the three binom_sum problems from library.toml as   *)
(* one state machine, checked against the specifications on every n in     *)
(* 0..MaxN.                                                                *)
(*                                                                         *)
(*   binom_sum_incl  sum_{j=0}^{n}   sum_{i=j}^{n}   C(i, j) = 2^(n+1) - 1 *)
(*   binom_sum_excl  sum_{j=0}^{n-1} sum_{i=j}^{n-1} C(i, j) = 2^n - 1     *)
(*   binom_sum_pos   sum_{j=1}^{n}   sum_{i=j}^{n}   C(i, j)               *)
(*                                              = 2^(n+1) - (n+1) - 1      *)
(*                                                                         *)
(*   def binom_incl_pow2(n):                                               *)
(*       top = len(range(n + 1))      # excl: len(range(n))                *)
(*       return (1 << top) - 1        # pos:  (1 << top) - top - 1         *)
(*                                                                         *)
(* All three sum C(i, j) over First <= j <= i < top, with First = 0 or 1   *)
(* and top = n + Shift. The machine walks the triangle one row i at a      *)
(* time (the loops swapped): row holds Pascal's row i, each row adds its   *)
(* entries from First on, and the row of Pascal's triangle sums to 2^i.    *)
(* Oracle is the double sum as the specification writes it (j outer,       *)
(* i inner) with C from Pascal's rule, so FinalCorrect is the identity.    *)
(*                                                                         *)
(* Decoy = FALSE is the closed form of the library.                        *)
(* Decoy = TRUE  is the *_no_minus_decoy: the last -1 dropped, n = 0       *)
(* gives 1 (2 for incl), not 0 (1 for incl). TLC should report a           *)
(* violation (BinomSum*_decoy.cfg).                                        *)
(* TLC integers are 32 bits: MaxN = 12 keeps 2^(n+1) small.                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, First, Shift, Decoy

RECURSIVE Pow2(_)
Pow2(k) == IF k = 0 THEN 1 ELSE 2 * Pow2(k - 1)

RECURSIVE SumSeq(_)
SumSeq(s) == IF s = << >> THEN 0 ELSE Head(s) + SumSeq(Tail(s))

\* C(i, j) by Pascal's rule, 0 <= j <= i
RECURSIVE C(_, _)
C(i, j) == IF j = 0 \/ j = i THEN 1 ELSE C(i - 1, j - 1) + C(i - 1, j)

\* sum_{k=i}^{top-1} C(k, j)
RECURSIVE Column(_, _, _)
Column(j, i, top) == IF i >= top THEN 0 ELSE C(i, j) + Column(j, i + 1, top)

\* sum_{j=First}^{top-1} sum_{i=j}^{top-1} C(i, j): the specification
RECURSIVE Oracle(_, _)
Oracle(j, top) == IF j >= top THEN 0 ELSE Column(j, j, top) + Oracle(j + 1, top)

\* the replacement: (1 << top) - 1, minus top for pos
Closed(top) == IF Decoy THEN Pow2(top) - First * top
               ELSE Pow2(top) - 1 - First * top

VARIABLES n, top, i, row, total, result, pc
vars == <<n, top, i, row, total, result, pc>>

Init ==
    /\ n \in 0..MaxN
    /\ top = n + Shift
    /\ i = 0
    /\ row = << 1 >>
    /\ total = 0
    /\ result = 0
    /\ pc = "scan"

\* one row: add C(i, j) for j = First..i, then Pascal's rule gives row i + 1
Scan ==
    /\ pc = "scan"
    /\ IF i >= top
       THEN /\ pc' = "done"
            /\ result' = Closed(top)
            /\ UNCHANGED <<i, row, total>>
       ELSE /\ total' = total + SumSeq(SubSeq(row, First + 1, Len(row)))
            /\ row' = [k \in 1..(Len(row) + 1) |->
                         IF k = 1 \/ k = Len(row) + 1 THEN 1 ELSE row[k - 1] + row[k]]
            /\ i' = i + 1
            /\ UNCHANGED <<pc, result>>
    /\ UNCHANGED <<n, top>>

Done == pc = "done" /\ UNCHANGED vars

Next == Scan \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Scan)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 0..(MaxN + 1)
    /\ total \in Nat
    /\ result \in Int
    /\ pc \in {"scan", "done"}

\* The row is Pascal's row i.
RowIsPascal == \A k \in 1..Len(row) : Len(row) = i + 1 /\ row[k] = C(i, k - 1)

\* A row of Pascal's triangle sums to 2^i.
RowSum == SumSeq(row) = Pow2(i)

\* The rows seen so far are the double sum with top = i.
TotalIsOracle == total = Oracle(First, i)

\* Same result as the oracle.
FinalCorrect == pc = "done" => result = Oracle(First, top)

Terminates == <>(pc = "done")
=============================================================================
