--------------------------- MODULE BenjaminiHochberg ---------------------------
(***************************************************************************)
(* bh_suffix_min from library.toml as a state machine, checked against the *)
(* benjamini_hochberg specification (the suffix-minimum oracle below) for  *)
(* every ascending p-value sequence of length <= MaxLen over 1..MaxVal.    *)
(*                                                                         *)
(* The sort is the input's precondition here (p nondecreasing), so rank k  *)
(* is position k and the backward walk is exactly what the sort feeds.     *)
(* p-values are scaled integers: the algorithm only compares ratios.      *)
(*                                                                         *)
(*   k = n; run = +infinity (1/0)                                           *)
(*   while k >= 1:                                                         *)
(*       term = p[k] * n / k                                               *)
(*       run = min(run, term)          (by cross-multiplication)           *)
(*       q[k] = run                                                       *)
(*       k = k - 1                                                        *)
(*                                                                         *)
(* NoPropagate = 1 is bh_nopropagate_decoy: each rank keeps its own term,   *)
(* the running minimum is not carried down. TLC should report a violation  *)
(* (BenjaminiHochberg_decoy.cfg): p = <<2, 3>> gives q[1] = 4 while the     *)
(* suffix minimum is 3.                                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, MaxVal, NoPropagate

Inputs == UNION {[1..n -> 1..MaxVal] : n \in 0..MaxLen}

\* the sort feeds the backward walk: only nondecreasing sequences
SortedInputs == {s \in Inputs : \A i \in 1..(Len(s) - 1) : s[i] <= s[i + 1]}

VARIABLES p, k, runN, runD, qn, qd, pc
vars == <<p, k, runN, runD, qn, qd, pc>>

n == Len(p)

\* the rank-k term p[k] * n / k, as a fraction
TermN == p[k] * n
TermD == k

Init ==
    /\ p \in SortedInputs
    /\ k = Len(p)
    /\ runN = 1
    /\ runD = 0  \* +infinity: the first step takes the term
    /\ qn = [r \in 1..Len(p) |-> 1]
    /\ qd = [r \in 1..Len(p) |-> 1]
    /\ pc = IF Len(p) = 0 THEN "done" ELSE "scan"

\* one rank: carry the minimum (the decoy keeps the term) and store it
Step ==
    /\ pc = "scan"
    /\ LET take == NoPropagate = 1 \/ TermN * runD <= runN * TermD
       IN /\ runN' = IF take THEN TermN ELSE runN
          /\ runD' = IF take THEN TermD ELSE runD
          /\ qn' = [qn EXCEPT ![k] = runN']
          /\ qd' = [qd EXCEPT ![k] = runD']
    /\ k' = k - 1
    /\ pc' = IF k = 1 THEN "done" ELSE "scan"
    /\ UNCHANGED <<p>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p \in Inputs
    /\ k \in 0..MaxLen
    /\ runN \in 1..(MaxLen * MaxVal)
    /\ runD \in 0..MaxLen
    /\ qn \in [1..n -> 1..(MaxLen * MaxVal)]
    /\ qd \in [1..n -> 1..MaxLen]
    /\ pc \in {"scan", "done"}

\* every stored rank is the minimum of the terms from it to the top
SuffixMin ==
    \A r \in (k + 1)..n :
        /\ \A j \in r..n : qn[r] * j <= p[j] * n * qd[r]
        /\ \E j \in r..n : qn[r] * j = p[j] * n * qd[r]

\* q never decreases as the rank grows (each suffix contains the next)
Monotone == \A r \in 1..(n - 1) : qn[r] * qd[r + 1] <= qn[r + 1] * qd[r]

FinalCorrect ==
    pc = "done" =>
        \A r \in 1..n :
            /\ \A j \in r..n : qn[r] * j <= p[j] * n * qd[r]
            /\ \E j \in r..n : qn[r] * j = p[j] * n * qd[r]

Terminates == <>(pc = "done")
===============================================================================
