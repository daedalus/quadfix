------------------------------ MODULE BlockFillCount ------------------------------
(***************************************************************************)
(* block_fill_count_running from library.toml as a state machine, checked   *)
(* against the run-length automaton of oracle_block_fill_count for every n  *)
(* in 0..MaxN, and against the slice sum of block_fill_count_slices.        *)
(*                                                                         *)
(*   ways = [1, 1, 1]; prefix = 0                                          *)
(*   for i in range(3, n + 1):                                             *)
(*       ways.append(ways[i - 1] + 1 + prefix)                             *)
(*       prefix += ways[i - 3]                                             *)
(*   return ways[n]                                                        *)
(*                                                                         *)
(* One step per i. Early = 1 adds ways[i - 3] to the prefix before using    *)
(* it, which is block_fill_count_long_prefix_decoy. TLC should report a     *)
(* violation (BlockFillCount_decoy.cfg): n = 3 gives 3, not 2.             *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Early

\* the automaton: rows ending in an open run of 0, 1, 2 or >= 3 filled cells
RECURSIVE Runs(_)
Runs(n) == IF n = 0 THEN <<1, 0, 0, 0>>
           ELSE LET r == Runs(n - 1) IN <<r[1] + r[4], r[1], r[2], r[3] + r[4]>>

Oracle(n) == Runs(n)[1] + Runs(n)[4]

\* sum(ways[: k]) for the 0-based list ways (a 1-based sequence here)
RECURSIVE Prefix(_, _)
Prefix(w, k) == IF k <= 0 THEN 0 ELSE w[k] + Prefix(w, k - 1)

VARIABLES n, ways, prefix, i
vars == <<n, ways, prefix, i>>

Init ==
    /\ n \in 0..MaxN
    /\ ways = <<1, 1, 1>>
    /\ prefix = 0
    /\ i = 3

Step ==
    /\ i <= n
    /\ LET used == IF Early = 1 THEN prefix + ways[i - 2] ELSE prefix IN
       /\ ways' = Append(ways, ways[i] + 1 + used)
       /\ prefix' = prefix + ways[i - 2]
    /\ i' = i + 1
    /\ UNCHANGED n

Done == i > n /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxN
    /\ i \in 3..(MaxN + 1)
    /\ Len(ways) = i

\* the carried prefix is the slice sum(ways[: i - 3]) of the reference
PrefixExact == prefix = Prefix(ways, i - 3)

\* every entry so far is the automaton's count (ways[k] is f(k - 1), 1-based)
EntriesExact == Early = 0 => \A k \in 1..Len(ways) : ways[k] = Oracle(k - 1)

FinalCorrect == i > n => ways[n + 1] = Oracle(n)

Terminates == <>(i > n)
=============================================================================
