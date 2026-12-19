------------------------- MODULE NextPolyTerms -------------------------
(***************************************************************************)
(* npt_differences as a state machine: one transition per item of ys       *)
(* updates the difference table's diagonal (diag[j] = the (j - 1)-th       *)
(* difference ending at the latest item) and appends its sum, the next    *)
(* term of the lowest-degree polynomial through the prefix. Checked       *)
(* against Newton's forward formula P_k(k + 1) = sum over i of            *)
(* (-1)^(k - i) C(k, i - 1) ys[i] for every sequence of length <= MaxLen  *)
(* over Vals. The non-int fallback (the Lagrange fit) is not modelled.     *)
(* Mode = "lowdegree" is npt_lowdegree_decoy (the top difference dropped): *)
(* TLC should report a violation of FinalCorrect. The float decoy has no  *)
(* integer model; it is checked in Python.                                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Vals, Mode

RECURSIVE Fact(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Choose(n, r) == Fact(n) \div (Fact(r) * Fact(n - r))
Sign(e) == IF e % 2 = 0 THEN 1 ELSE -1

RECURSIVE SumTo(_, _)
SumTo(f, n) == IF n = 0 THEN 0 ELSE f[n] + SumTo(f, n - 1)

\* Newton: the next term after the first k items
Oracle(ys, k) == SumTo([i \in 1..k |-> Sign(k - i) * Choose(k, i - 1) * ys[i]], k)

\* the (j - 1)-th difference ending at item i
Delta(ys, i, j) == SumTo([t \in 1..j |-> Sign(t - 1) * Choose(j - 1, t - 1) * ys[i - t + 1]], j)

\* the inner loop at once: d[1] = y, d[j + 1] = d[j] - diag[j]
RECURSIVE NewDiag(_, _, _)
NewDiag(diag, y, j) ==
    IF j > Len(diag) THEN <<y>>
    ELSE <<y>> \o NewDiag(diag, y - diag[j], j + 1)

Seqs == UNION {[1..n -> Vals] : n \in 0..MaxLen}

VARIABLES ys, i, diag, out
vars == <<ys, i, diag, out>>

Init ==
    /\ ys \in Seqs
    /\ i = 0
    /\ diag = <<>>
    /\ out = <<>>

\* item i + 1: shift it down the diagonal, then sum (the decoy drops the top)
Step ==
    /\ i < Len(ys)
    /\ LET d == NewDiag(diag, ys[i + 1], 1)
           top == IF Mode = "lowdegree" /\ Len(d) > 1 THEN Len(d) - 1 ELSE Len(d)
       IN /\ diag' = d
          /\ out' = Append(out, SumTo(d, top))
    /\ i' = i + 1
    /\ UNCHANGED ys

Finish == i = Len(ys) /\ UNCHANGED vars

Next == Step \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 0..MaxLen
    /\ Len(diag) = i
    /\ Len(out) = i

\* after i items: diag holds the differences ending at item i, out the next terms
Inv ==
    /\ \A j \in 1..i : diag[j] = Delta(ys, i, j)
    /\ \A k \in 1..i : out[k] = Oracle(ys, k)

FinalCorrect == i = Len(ys) => \A k \in 1..i : out[k] = Oracle(ys, k)

Terminates == <>(i = Len(ys))
=============================================================================
