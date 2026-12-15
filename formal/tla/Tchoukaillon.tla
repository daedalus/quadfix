--------------------------- MODULE Tchoukaillon -----------------------------
(***************************************************************************)
(* tchoukaillon_prefix from library.toml as a state machine, checked        *)
(* against the `tchoukaillon` specification (oracle_tchoukaillon) for every *)
(* n <= MaxN. OEIS A382454: a(n) = M(2n+1, n), the Mahonian number.         *)
(*                                                                         *)
(*   if n = 0: return 1                                                    *)
(*   p = [1]                                                               *)
(*   for j in 1..2n+1:                                                     *)
(*       m = min(len(p) + j - 1, n + 1)                                    *)
(*       pre = prefix sums of p (length len(p) + 1, pre[0] = 0)            *)
(*       L = len(p)                                                        *)
(*       p = [pre[min(i, L-1) + 1] - pre[max(0, i - j + 1)] for i in 0..m-1] *)
(*   return p[n]                                                           *)
(*                                                                         *)
(* The prefix sum replaces the O(j) inner loop of tchoukaillon_loop with a *)
(* single O(1) difference per element, dropping the bound from O(n^3) to    *)
(* O(n^2). The hidden np[:n+1] slice copy is gone (the comprehension caps  *)
(* length to m).                                                           *)
(*                                                                         *)
(* TLC integers are 32 bits: a(7) = 66013 is the largest value below 2^31, *)
(* so MaxN = 7 keeps the proof in range.                                   *)
(*                                                                         *)
(* OffByOne = TRUE is tchoukaillon_off_by_one_decoy (pre[min(i, L-1)]      *)
(* instead of pre[min(i, L-1) + 1]). TLC reports a FinalCorrect violation  *)
(* (Tchoukaillon_decoy.cfg): a(1) returns 0, not 2.                        *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, OffByOne

\* oracle_tchoukaillon: a(n) = M(2n+1, n), the Mahonian number: permutations
\* of 1..N with K inversions. A DP over (positions, inversions) so MaxN = 7
\* stays tractable. M(N, K) = sum_{j=0..N-1} M(N-1, K-j), M(0, 0) = 1.
\* Sum of a finite integer set S (empty -> 0).
\* min and max of a finite integer set
SetMin(S) == CHOOSE m \in S : \A x \in S : m <= x
SetMax(S) == CHOOSE m \in S : \A x \in S : m >= x

SumSet(S) ==
    LET B == S \cup {-1}  \* a nonempty set even when S is empty
        Lo == SetMin(B)
        Hi == SetMax(B)
        RECURSIVE Add(_, _)
        Add(j, acc) == IF j > Hi THEN acc ELSE Add(j + 1, acc + (IF j \in S THEN j ELSE 0))
    IN Add(Lo, 0)

\* One DP row of M(i, .) over k in 0..N (domain = the pad bound, so every
\* k - j with j < i stays in range): from the row for i-1 positions.
MahonianStep(prev, i, N) ==
    [k \in 0..N |->
        \* sum_{j=0..i-1} M(i-1, k-j), a negative inversion count contributing 0
        \* (the range is capped at k so k - j is never negative: no short-circuit
        \* in set comprehensions, so the index must stay in range by construction)
        SumSet({prev[k - j] : j \in 0..(IF i - 1 < k THEN i - 1 ELSE k)})]
RECURSIVE MahonianRows(_, _, _)
MahonianRows(i, row, N) ==
    IF i = 0 THEN row ELSE MahonianRows(i - 1, MahonianStep(row, i, N), N)

Mahonian(N, K) ==
    MahonianRows(N, [k \in 0..N |-> IF k = 0 THEN 1 ELSE 0], N)[K]

\* a function [i \in 1..n |-> ...] as the sequence <<f[1], ..., f[n]>>
RECURSIVE ToSeq(_, _)
ToSeq(f, n) == IF n = 0 THEN <<>> ELSE ToSeq(f, n - 1) \o <<f[n]>>

\* prefix sums of a sequence s: pre[1] = s[1], pre[k] = pre[k-1] + s[k]
Prefix(s) == ToSeq([k \in 1..Len(s) |-> SumSet({s[i] : i \in 1..k})], Len(s))

\* min(a, b)
Min(a, b) == IF a < b THEN a ELSE b
\* max(a, b)
Max(a, b) == IF a > b THEN a ELSE b

VARIABLES n, j, p, pc
vars == <<n, j, p, pc>>

\* the new p after one outer iteration; mirrors the comprehension
NewP(old_p, jv, n_val) ==
    LET L == Len(old_p)
        m == Min(L + jv - 1, n_val + 1)
        pre == <<0>> \o Prefix(old_p)
        \* pre has length L + 1 (pre[1] = 0); pre[k+1] - pre[k] = old_p[k]
        Index(i) == IF OffByOne THEN Min(i, L - 1) + 1 ELSE Min(i, L - 1) + 2
        Diff(i) == pre[Index(i)] - pre[Max(0, i - jv + 1) + 1]
    IN ToSeq([k \in 1..m |-> Diff(k - 1)], m)

Init ==
    /\ n \in 0..MaxN
    /\ j = 1
    /\ p = <<1>>
    /\ pc = IF n = 0 THEN "done" ELSE "loop"

\* for j in 1..2n+1: p = NewP(p, j, n); j := j + 1
Loop ==
    /\ pc = "loop"
    /\ IF j > 2 * n + 1
       THEN pc' = "done" /\ UNCHANGED <<j, p>>
       ELSE p' = NewP(p, j, n) /\ j' = j + 1 /\ UNCHANGED pc
    /\ UNCHANGED n

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ j \in 1..(2 * MaxN + 2)
    /\ Len(p) <= n + 1
    /\ pc \in {"loop", "done"}

\* At pc = "done", p[n+1] (1-indexed) equals the oracle. n = 0 short-circuits.
\* (Len(p) = n + 1 guards the index: an invariant is checked in every state,
\* and \A in p[n + 1] must stay in range while the loop is still running)
FinalCorrect ==
    IF pc /= "done"
    THEN TRUE
    ELSE Head(p) = 1 /\ (IF n = 0 THEN TRUE ELSE Len(p) = n + 1 /\ p[n + 1] = Mahonian(2 * n + 1, n))

\* The list never exceeds n + 1 entries (the comprehension's m cap).
Bounded == pc = "loop" => Len(p) <= n + 1

Terminates == <>(pc = "done")
=============================================================================
