----------------------------- MODULE EulercoinSum -----------------------------
(***************************************************************************)
(* eulercoin_sum_euclid from library.toml as a state machine, checked       *)
(* against oracle_eulercoin_sum for every 2 <= m <= MaxM and every          *)
(* 1 <= inc < m with gcd(inc, m) = 1 (the cutoff below m = 10 only selects  *)
(* the walk itself, so the model takes every m).                           *)
(*                                                                         *)
(*   lo = hi = inc % m; total = lo                                         *)
(*   while lo > 1:                                                         *)
(*       gap = m - hi                                                      *)
(*       if lo > gap:                                                      *)
(*           q = (lo - 1) // gap                                           *)
(*           total += q * lo - gap * q * (q + 1) // 2; lo -= q * gap       *)
(*       else:                                                             *)
(*           hi += (m - 1 - hi) // lo * lo                                 *)
(*                                                                         *)
(* Grow = 0 stops at the first step that would grow hi, which is            *)
(* eulercoin_sum_first_run_decoy. TLC should report a violation             *)
(* (EulercoinSum_decoy.cfg): (2, 5) gives 2, not 3.                        *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxM, Grow

Gcd(a, b) == CHOOSE d \in 1..b : a % d = 0 /\ b % d = 0 /\
                                 \A e \in 1..b : (a % e = 0 /\ b % e = 0) => e <= d

Term(inc, m, k) == (k * inc) % m

\* the eulercoins: terms smaller than every earlier term
Coins(inc, m) == {Term(inc, m, k) : k \in {k \in 1..(m - 1) :
                     \A j \in 1..(k - 1) : Term(inc, m, k) < Term(inc, m, j)}}

RECURSIVE SumSet(_)
SumSet(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : TRUE IN x + SumSet(S \ {x})

\* oracle_eulercoin_sum
Oracle(inc, m) == SumSet(Coins(inc, m))

VARIABLES inc, m, lo, hi, total, pc
vars == <<inc, m, lo, hi, total, pc>>

Init ==
    /\ m \in 2..MaxM
    /\ inc \in {i \in 1..(m - 1) : Gcd(i, m) = 1}
    /\ lo = inc
    /\ hi = inc
    /\ total = inc
    /\ pc = "loop"

Loop ==
    /\ pc = "loop"
    /\ IF lo > 1
       THEN LET gap == m - hi IN
            IF lo > gap
            THEN LET q == (lo - 1) \div gap IN
                 /\ total' = total + q * lo - (gap * q * (q + 1)) \div 2
                 /\ lo' = lo - q * gap
                 /\ UNCHANGED <<hi, pc>>
            ELSE IF Grow = 1
                 THEN /\ hi' = hi + ((m - 1 - hi) \div lo) * lo
                      /\ UNCHANGED <<lo, total, pc>>
                 ELSE pc' = "done" /\ UNCHANGED <<lo, hi, total>>
       ELSE pc' = "done" /\ UNCHANGED <<lo, hi, total>>
    /\ UNCHANGED <<inc, m>>

Done == pc = "done" /\ UNCHANGED vars

Next == Loop \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Loop)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in 2..MaxM
    /\ lo \in 1..(m - 1)
    /\ hi \in 1..(m - 1)
    /\ lo <= hi
    /\ pc \in {"loop", "done"}

\* lo is a coin and the total holds exactly the coins down to it
CoinsAbove == lo \in Coins(inc, m) /\ total = SumSet({c \in Coins(inc, m) : c >= lo})

\* hi is a term of the sequence
HiIsTerm == \E k \in 1..(m - 1) : Term(inc, m, k) = hi

FinalCorrect == pc = "done" => total = Oracle(inc, m)

Terminates == <>(pc = "done")
=============================================================================
