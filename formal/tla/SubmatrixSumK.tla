---------------------------- MODULE SubmatrixSumK ----------------------------
(***************************************************************************)
(* submat_prefix_counts from library.toml (exact-int path) as a state      *)
(* machine, checked against the `submatrix_sum_k` specification            *)
(* (oracle_submatrix_sum_k: non-empty rectangles whose cells sum to k) on  *)
(* every rows x cols matrix over Vals with rows <= MaxR, cols <= MaxC and  *)
(* every k in Ks.                                                          *)
(*                                                                         *)
(*   if rows > cols: m = transpose(m)                                      *)
(*   for top in range(rows):                                               *)
(*       sums = [0] * cols                                                 *)
(*       for bottom in range(top, rows):                                   *)
(*           sums[j] += m[bottom][j] for every j        # one step         *)
(*           seen = {0: 1}; p = 0                                          *)
(*           for s in sums:                             # one step each    *)
(*               p += s; count += seen.get(p - k, 0); seen[p] += 1         *)
(*                                                                         *)
(* The dict is a function over every sum that can occur; a key outside     *)
(* that range was never inserted, so `get` returns 0. The guarded scan     *)
(* (non-int cells, ragged rows) is the reference loop, checked in Python.  *)
(*                                                                         *)
(* NoSeed = FALSE is submat_prefix_counts.                                 *)
(* NoSeed = TRUE is submat_noseed_decoy: seen starts empty, so a run from  *)
(* the first column is never counted. TLC should report a violation        *)
(* (SubmatrixSumK_decoy.cfg): <<<<1>>>> with k = 1 gives 0, not 1.         *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxR, MaxC, NoSeed

\* the cfg parser rejects negative literals, so the values are fixed here
Vals == -1..1
Ks == -1..2
Sums == (-(MaxR * MaxC))..(MaxR * MaxC)

\* Python: cols = len(m[0]) if rows else 0
NR(x) == Len(x)
NC(x) == IF Len(x) = 0 THEN 0 ELSE Len(x[1])

Inputs == UNION { [1..r -> [1..c -> Vals]] : r \in 0..MaxR, c \in 0..MaxC }

Transpose(x) == [c \in 1..NC(x) |-> [r \in 1..NR(x) |-> x[r][c]]]

RECURSIVE RowSum(_, _, _, _)
RowSum(x, r, lo, hi) == IF lo > hi THEN 0 ELSE x[r][lo] + RowSum(x, r, lo + 1, hi)

RECURSIVE RectSum(_, _, _, _, _)
RectSum(x, t, b, lo, hi) ==
    IF t > b THEN 0 ELSE RowSum(x, t, lo, hi) + RectSum(x, t + 1, b, lo, hi)

\* rectangles of x with row pair (t, b) before (top, bot) in row-major order
Hits(x, kk, Before(_, _)) ==
    Cardinality({ q \in (1..NR(x)) \X (1..NR(x)) \X (1..NC(x)) \X (1..NC(x)) :
                    /\ q[1] <= q[2] /\ q[3] <= q[4]
                    /\ Before(q[1], q[2])
                    /\ RectSum(x, q[1], q[2], q[3], q[4]) = kk })

Always(t, b) == TRUE

\* oracle_submatrix_sum_k
Oracle(x, kk) == Hits(x, kk, Always)

Lookup(sn, s) == IF s \in Sums THEN sn[s] ELSE 0

SeedSeen == [s \in Sums |-> IF s = 0 /\ ~NoSeed THEN 1 ELSE 0]

VARIABLES m, k, w, top, bot, sums, seen, p, j, count, pc
vars == <<m, k, w, top, bot, sums, seen, p, j, count, pc>>

Init ==
    /\ m \in Inputs
    /\ k \in Ks
    /\ w = IF NR(m) > NC(m) THEN Transpose(m) ELSE m
    /\ top = 1
    /\ bot = 1
    /\ sums = [c \in 1..NC(w) |-> 0]
    /\ seen = SeedSeen
    /\ p = 0
    /\ j = 1
    /\ count = 0
    /\ pc = IF NR(w) = 0 THEN "done" ELSE "add"

\* row bot added to the column sums; a fresh prefix scan starts
AddRow ==
    /\ pc = "add"
    /\ sums' = [c \in 1..NC(w) |-> sums[c] + w[bot][c]]
    /\ seen' = SeedSeen
    /\ p' = 0
    /\ j' = 1
    /\ pc' = "scan"
    /\ UNCHANGED <<m, k, w, top, bot, count>>

\* one column: the prefix grows, earlier prefixes p - k are runs summing to k
ScanCol ==
    /\ pc = "scan"
    /\ j <= NC(w)
    /\ LET t == p + sums[j]
       IN /\ p' = t
          /\ count' = count + Lookup(seen, t - k)
          /\ seen' = [seen EXCEPT ![t] = @ + 1]
    /\ j' = j + 1
    /\ UNCHANGED <<m, k, w, top, bot, sums, pc>>

\* the row pair is finished: the next bottom, or the next top with zero sums
NextPair ==
    /\ pc = "scan"
    /\ j > NC(w)
    /\ IF bot < NR(w)
          THEN /\ bot' = bot + 1 /\ pc' = "add" /\ UNCHANGED <<top, sums>>
          ELSE IF top < NR(w)
                  THEN /\ top' = top + 1
                       /\ bot' = top + 1
                       /\ sums' = [c \in 1..NC(w) |-> 0]
                       /\ pc' = "add"
                  ELSE /\ pc' = "done" /\ UNCHANGED <<top, bot, sums>>
    /\ UNCHANGED <<m, k, w, seen, p, j, count>>

Done == pc = "done" /\ UNCHANGED vars

Next == AddRow \/ ScanCol \/ NextPair \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(AddRow \/ ScanCol \/ NextPair)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in Inputs
    /\ k \in Ks
    /\ top \in 1..MaxR
    /\ bot \in 1..MaxR
    /\ p \in Sums
    /\ seen \in [Sums -> Nat]
    /\ count \in Nat
    /\ pc \in {"add", "scan", "done"}

\* the transpose keeps every rectangle sum: the count is the same
TransposeKeeps == Oracle(w, k) = Oracle(m, k)

\* sums hold the column sums of rows top..bot once row bot is added
SumsAreColumns ==
    pc = "scan" => \A c \in 1..NC(w) : sums[c] = RectSum(w, top, bot, c, c)

\* at the start of a row pair, count is every earlier pair's hits
PairBefore(t, b) == t < top \/ (t = top /\ b < bot)
CountAtPair == pc = "add" => count = Hits(w, k, PairBefore)

FinalCorrect == pc = "done" => count = Oracle(m, k)

Terminates == <>(pc = "done")
=============================================================================
