------------------------------ MODULE StreakCount ------------------------------
(***************************************************************************)
(* streak_count_lcm from library.toml, checked against the walk of          *)
(* streak_count_walk for every 1 <= s <= MaxS and 0 <= N <= MaxN.          *)
(*                                                                         *)
(*   m = max(N - 2, 0)                                                     *)
(*   return m // lcm(1..s) - m // lcm(1..s+1)                              *)
(*                                                                         *)
(* The machine walks n = 2..N-1 as the Python reference does, one n per    *)
(* step; the count equals the closed form of the prefix at every step.     *)
(* The cutoff below s + 6 only selects the walk itself.                    *)
(*                                                                         *)
(* Second = 1 is streak_count_lcm.                                         *)
(* Second = 0 drops the lcm(1..s+1) term, streak_count_first_term_decoy     *)
(* (StreakCount_decoy.cfg): (s, N) = (1, 4) gives 2, not 1.                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxS, MaxN, Second

\* lcm(1..k): the least positive multiple of every i in 1..k (lcm(1..5) = 60)
Lcm(k) == CHOOSE m \in 1..60 : (\A i \in 1..k : m % i = 0) /\
                               \A x \in 1..(m - 1) : \E i \in 1..k : x % i # 0

\* streak(n): the largest k with i + 1 dividing n + i for every i < k
Streak(n) == CHOOSE k \in 1..(MaxS + 2) : (\A i \in 1..(k - 1) : (n + i) % (i + 1) = 0)
                                         /\ (n + k) % (k + 1) # 0

ClosedForm(s, nmax) ==
    LET m == IF nmax > 2 THEN nmax - 2 ELSE 0
    IN m \div Lcm(s) - (IF Second = 1 THEN m \div Lcm(s + 1) ELSE 0)

VARIABLES s, nmax, n, count
vars == <<s, nmax, n, count>>

Init ==
    /\ s \in 1..MaxS
    /\ nmax \in 0..MaxN
    /\ n = 2
    /\ count = 0

\* for n in range(2, N): count += streak(n) == s
Step ==
    /\ n < nmax
    /\ count' = count + (IF Streak(n) = s THEN 1 ELSE 0)
    /\ n' = n + 1
    /\ UNCHANGED <<s, nmax>>

Done == n >= nmax /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in 1..MaxS
    /\ nmax \in 0..MaxN
    /\ n \in 2..(MaxN + 2)
    /\ count \in 0..MaxN

\* the walk so far equals the closed form for the bound n
PrefixClosed == Second = 1 => count = ClosedForm(s, n)

FinalCorrect == n >= nmax => count = ClosedForm(s, nmax)

Terminates == <>(n >= nmax)
=============================================================================
