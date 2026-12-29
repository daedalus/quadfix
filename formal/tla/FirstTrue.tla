---------------------------- MODULE FirstTrue ----------------------------
(***************************************************************************)
(* first_true_bisect from library.toml as a state machine, checked against *)
(* the `first_true` specification (oracle_first_true) for every threshold *)
(* in 0..MaxN+1 on lo = 0, hi = MaxN, where predicate(x) is x >= threshold.*)
(*                                                                         *)
(*   if lo > hi or not predicate(hi): return None                         *)
(*   while lo < hi:                                                      *)
(*       mid = (lo + hi) // 2                                            *)
(*       if predicate(mid): hi = mid                                     *)
(*       else: lo = mid + 1                                              *)
(*   return lo                                                           *)
(*                                                                         *)
(* result = -1 represents None. The bracket invariant says that while the *)
(* loop runs and predicate(hi) holds, lo <= threshold <= hi.              *)
(*                                                                         *)
(* Exclusive = TRUE is first_true_exclusive_decoy: it starts with hi - 1, *)
(* treating hi as exclusive, so threshold = MaxN is missed                *)
(* (FirstTrue_decoy.cfg). TLC should report a violation of FinalCorrect.  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxN, Exclusive

\* oracle_first_true: smallest x in 0..MaxN with x >= threshold, or -1
Oracle(threshold) == IF threshold <= MaxN THEN threshold ELSE -1

VARIABLES threshold, lo, hi, result, pc
vars == <<threshold, lo, hi, result, pc>>

Top == IF Exclusive THEN hi - 1 ELSE hi

Init ==
    /\ threshold \in 0..(MaxN + 1)
    /\ lo = 0
    /\ hi = MaxN
    /\ result = -1
    /\ pc = "run"

\* predicate(top) is false or the range is empty: no argument holds
FinishNone ==
    /\ pc = "run"
    /\ (lo > Top \/ Top < threshold)
    /\ result' = -1
    /\ pc' = "done"
    /\ UNCHANGED <<lo, hi>>

\* lo = top and predicate(top) holds: lo is the answer
FinishFound ==
    /\ pc = "run"
    /\ lo <= Top
    /\ Top >= threshold
    /\ lo = Top
    /\ result' = lo
    /\ pc' = "done"
    /\ UNCHANGED <<lo, hi>>

\* predicate(mid) holds: keep the left half, including mid
ShrinkLeft ==
    /\ pc = "run"
    /\ lo < Top
    /\ Top >= threshold
    /\ (lo + Top) \div 2 >= threshold
    /\ hi' = (lo + Top) \div 2
    /\ UNCHANGED <<lo, result, pc>>

\* predicate(mid) fails: drop the left half up to mid
ShrinkRight ==
    /\ pc = "run"
    /\ lo < Top
    /\ Top >= threshold
    /\ (lo + Top) \div 2 < threshold
    /\ lo' = (lo + Top) \div 2 + 1
    /\ UNCHANGED <<hi, result, pc>>

Step ==
    /\ pc = "run"
    /\ (FinishNone \/ FinishFound \/ ShrinkLeft \/ ShrinkRight)
    /\ UNCHANGED <<threshold>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ threshold \in 0..(MaxN + 1)
    /\ lo \in 0..MaxN
    /\ hi \in 0..MaxN
    /\ result \in -1..MaxN
    /\ pc \in {"run", "done"}

\* while looping with a true top, the answer stays bracketed
Bracket ==
    pc = "run" /\ Top >= threshold => lo <= threshold /\ threshold <= Top

FinalCorrect == pc = "done" => result = Oracle(threshold)

Terminates == <>(pc = "done")
=============================================================================
