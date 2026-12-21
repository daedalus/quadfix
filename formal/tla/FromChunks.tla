------------------------------ MODULE FromChunks ------------------------------
(***************************************************************************)
(* chunks_divide from library.toml as a state machine, checked against the  *)
(* `from_chunks` specification on every chunk list of length <= MaxLen over *)
(* Vals.                                                                    *)
(*                                                                          *)
(*   def chunks_divide(chunks):                                             *)
(*       def build(part):                                                   *)
(*           if not part: return 0                                          *)
(*           if len(part) == 1: return part[0]                              *)
(*           mid = len(part) // 2                                           *)
(*           low = build(part[:mid])                                        *)
(*           high = build(part[mid:])                                       *)
(*           return high * 10**mid + low                                    *)
(*       return build(chunks)                                               *)
(*                                                                          *)
(* The recursion is an explicit work stack. A `split` token for the         *)
(* half-open segment [lo, hi) expands to the left split, the right split    *)
(* and, below them, a `combine` token; `vals` holds the finished values,    *)
(* the right half's on top.                                                 *)
(*                                                                          *)
(* BadShift = FALSE is chunks_divide. BadShift = TRUE uses the high half's  *)
(* length, hi - mid, as the exponent (chunks_shift_decoy): [0, 0, 1] gives  *)
(* 1000, not 100 (FromChunks_decoy.cfg).                                    *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, BadShift

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

RECURSIVE Oracle(_)
Oracle(xs) == IF xs = <<>> THEN 0 ELSE Head(xs) + 10 * Oracle(Tail(xs))

OracleSegment(chunks, lo, hi) == Oracle(SubSeq(chunks, lo, hi - 1))

\* the standard Sequences module has no Last/Front
Top(s) == s[Len(s)]
Below(s) == SubSeq(s, 1, Len(s) - 1)

Split(lo, hi) == [kind |-> "split", lo |-> lo, hi |-> hi]
Combine(shift, width) == [kind |-> "combine", shift |-> shift, width |-> width]

VARIABLES chunks, work, vals, steps, pc
vars == <<chunks, work, vals, steps, pc>>

Init ==
    /\ chunks \in Inputs
    /\ work = << Split(1, Len(chunks) + 1) >>
    /\ vals = << >>
    /\ steps = 0
    /\ pc = "step"

\* One transition processes the token on top of the work stack.
Step ==
    /\ pc = "step"
    /\ work # << >>
    /\ LET w == Top(work)
       IN \/ /\ w.kind = "split"
             /\ w.hi - w.lo <= 1
             /\ vals' = Append(vals, IF w.hi = w.lo THEN 0 ELSE chunks[w.lo])
             /\ work' = Below(work)
          \/ /\ w.kind = "split"
             /\ w.hi - w.lo > 1
             /\ LET mid == w.lo + (w.hi - w.lo) \div 2
                IN work' = Append(
                       Append(
                           Append(Below(work), Combine(mid - w.lo, w.hi - w.lo)),
                           Split(mid, w.hi)),
                       Split(w.lo, mid))
             /\ vals' = vals
          \/ /\ w.kind = "combine"
             /\ LET low == vals[Len(vals) - 1]
                    high == vals[Len(vals)]
                    exponent == IF BadShift THEN w.width - w.shift ELSE w.shift
                IN vals' = Append(SubSeq(vals, 1, Len(vals) - 2), high * 10^exponent + low)
             /\ work' = Below(work)
    /\ steps' = steps + 1
    /\ UNCHANGED <<chunks, pc>>

Finish ==
    /\ pc = "step"
    /\ work = << >>
    /\ pc' = "done"
    /\ UNCHANGED <<chunks, work, vals, steps>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step) /\ WF_vars(Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ chunks \in Inputs
    /\ pc \in {"step", "done"}
    /\ steps \in 0..(3 * MaxLen + 1)
    /\ Len(work) <= 2 * Len(chunks) + 1
    /\ Len(vals) <= Len(chunks) + 1

\* every finished value is the oracle of some segment
ValsAreOracle ==
    \A p \in 1..Len(vals) :
        \E lo, hi \in 1..(Len(chunks) + 1) :
            lo <= hi /\ vals[p] = OracleSegment(chunks, lo, hi)

FinalCorrect ==
    pc = "done" => vals = << OracleSegment(chunks, 1, Len(chunks) + 1) >>

Terminates == <>(pc = "done")
=============================================================================
