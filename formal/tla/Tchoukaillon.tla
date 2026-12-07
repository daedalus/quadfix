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
(* instead of pre[min(i, L-1) + 1]). TLC should report a violation          *)
(* (Tchoukaillon_decoy.cfg): a(1) returns 0, not 2.                        *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, OffByOne

\* oracle_tchoukaillon: a(n) = M(2n+1, n) via the Mahonian recurrence.
\* M(N, K) = sum_{j=0..N-1} M(N-1, K-j), M(0, 0) = 1.
RECURSIVE Mahonian(_, _)
Mahonian(N, K) ==
    IF N = 0 THEN IF K = 0 THEN 1 ELSE 0
    ELSE SUM(j \in 0..(N - 1) : Mahonian(N - 1, K - j))

\* prefix sums of a sequence s: pre[1] = s[1], pre[k] = pre[k-1] + s[k]
RECURSIVE Prefix(_)
Prefix(s) == IF s = << >> THEN << >> ELSE
    LET rest == Prefix(SubSeq(s, 2, Len(s)))
    IN IF rest = << >> THEN <<Head(s)>> ELSE <<Head(s) + Head(rest)>> \o rest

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
        \* pre has length L + 1; pre[k+1] - pre[k] = old_p[k+1]
        Index(i) == IF OffByOne THEN Min(i, L - 1) ELSE Min(i, L - 1) + 1
        Diff(i) == pre[Index(i) + 1] - pre[Max(0, i - jv + 1) + 1]
    IN [k \in 1..m |-> Diff(k - 1)]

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
FinalCorrect == pc = "done" => Head(p) = 1 /\ (n > 0 => p[n + 1] = Mahonian(2 * n + 1, n))

\* The list never exceeds n + 1 entries (the comprehension's m cap).
Bounded == pc = "loop" => Len(p) <= n + 1

Terminates == <>(pc = "done")
=============================================================================
