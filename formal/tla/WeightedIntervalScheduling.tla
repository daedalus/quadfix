------------------------ MODULE WeightedIntervalScheduling ------------------------
(***************************************************************************)
(* weighted_interval_scheduling_dp from library.toml as a state machine,   *)
(* checked against the `weighted_interval_scheduling` specification        *)
(* (oracle_weighted_interval_scheduling). The input is the job list sorted *)
(* by finish (sorted() is a builtin): every such list of <= MaxJobs jobs   *)
(* [s, f, p) with 0 <= s < f <= MaxT and 0 <= p <= MaxP.                   *)
(*                                                                         *)
(*   best = [0]                                                            *)
(*   for i, (s, f, p) in enumerate(ordered):                               *)
(*       k = bisect_right(ends, s, 0, i)                                   *)
(*       best.append(max(best[-1], best[k] + p))                           *)
(*   return best[-1]                                                       *)
(*                                                                         *)
(* Strict = 1 uses bisect_left, which is                                   *)
(* weighted_interval_scheduling_strict_decoy. TLC should report a          *)
(* violation (WeightedIntervalScheduling_decoy.cfg): jobs [0, 1, 1] and    *)
(* [1, 2, 1] give 1, not 2.                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxJobs, MaxT, MaxP, Strict

VARIABLES jobs, n, i, best, pc
vars == <<jobs, n, i, best, pc>>

Job == {[s |-> x, f |-> y, p |-> z] : x \in 0..MaxT, y \in 0..MaxT, z \in 0..MaxP}
ValidJob == {j \in Job : j.s < j.f}

Max2(x, y) == IF x > y THEN x ELSE y

\* the oracle over the first m jobs: the best total of a pairwise compatible subset
Compatible(S) ==
    \A p \in S, q \in S :
        p = q \/ ~(jobs[p].s < jobs[q].f /\ jobs[q].s < jobs[p].f)

RECURSIVE SumOf(_)
SumOf(S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE x \in S : TRUE IN jobs[x].p + SumOf(S \ {x})

OracleN(m) ==
    LET totals == {SumOf(S) : S \in {T \in SUBSET (1..m) : Compatible(T)}}
    IN CHOOSE v \in totals : \A w \in totals : w <= v

\* k = bisect_right(ends, s, 0, i) (bisect_left when Strict = 1): the jobs among the
\* first i whose finish is <= s (< s), found by count because the finishes are sorted
Bisect(idx) ==
    LET s == jobs[idx + 1].s
    IN Cardinality({q \in 1..idx : IF Strict = 1 THEN jobs[q].f < s ELSE jobs[q].f <= s})

Init ==
    /\ n \in 0..MaxJobs
    /\ jobs \in {J \in [1..n -> ValidJob] : \A q \in 1..(n - 1) : J[q].f <= J[q + 1].f}
    /\ i = 0
    /\ best = <<0>>
    /\ pc = "loop"

Step ==
    /\ pc = "loop"
    /\ IF i < n
       THEN /\ best' = Append(best, Max2(best[i + 1], best[Bisect(i) + 1] + jobs[i + 1].p))
            /\ i' = i + 1
            /\ UNCHANGED pc
       ELSE /\ pc' = "done"
            /\ UNCHANGED <<i, best>>
    /\ UNCHANGED <<jobs, n>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ n \in 0..MaxJobs
    /\ jobs \in [1..n -> ValidJob]
    /\ i \in 0..n
    /\ Len(best) = i + 1
    /\ pc \in {"loop", "done"}

\* every filled entry is the optimum over that prefix of the sorted jobs
PrefixOptimal == \A m \in 0..i : best[m + 1] = OracleN(m)

\* Same result as the oracle.
FinalCorrect == pc = "done" => best[n + 1] = OracleN(n)

Terminates == <>(pc = "done")
=============================================================================
