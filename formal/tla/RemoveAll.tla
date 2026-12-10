------------------------------ MODULE RemoveAll -----------------------------
(***************************************************************************)
(* remove_all_filter from library.toml as a state machine, checked against *)
(* the `remove_all` specification on every list of length <= MaxLen over   *)
(* Vals and every target in Vals. Positions are 1-based. The phase limits  *)
(* (4 reference copies, 64 hops) are the constants Plain and Hops, small   *)
(* here so every phase is reached. The size cutoff below 256 items is the  *)
(* reference loop alone, the same as Plain = MaxLen, and is not modelled.  *)
(*                                                                         *)
(*   while x in out (at most Plain times): out.remove(x)                   *)
(*   out.append(x); pos = out.index(x)          # sentinel at end          *)
(*   for _ in range(Hops):                                                 *)
(*       if pos == end: out.pop(); return out                              *)
(*       del out[pos]; end -= 1; pos = out.index(x, pos)                   *)
(*   out[pos:] = [y for y in out[pos:end] if y != x]                       *)
(*                                                                         *)
(* Decoy = TRUE is remove_all_once_decoy: only the first copy of x is      *)
(* dropped (RemoveAll_decoy.cfg).                                          *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS MaxLen, Plain, Hops, Decoy

Vals == 0..2

Inputs == UNION { [1..n -> Vals] : n \in 0..MaxLen }

\* oracle_remove_all: the items that are not x, in order
Oracle(a, x) == SelectSeq(a, LAMBDA y : y # x)

Has(s, x) == \E p \in 1..Len(s) : s[p] = x

\* first position >= from holding x (the sentinel guarantees one exists)
IndexFrom(s, x, from) == CHOOSE p \in from..Len(s) : s[p] = x /\ \A q \in from..(p - 1) : s[q] # x

\* s without position p
Del(s, p) == SubSeq(s, 1, p - 1) \o SubSeq(s, p + 1, Len(s))

VARIABLES a, x, out, phase, left, pos, fin
vars == <<a, x, out, phase, left, pos, fin>>

Init ==
    /\ a \in Inputs
    /\ x \in Vals
    /\ out = a
    /\ phase = "plain"
    /\ left = IF Decoy THEN 1 ELSE Plain
    /\ pos = 1
    /\ fin = FALSE

\* the reference loop: remove the first copy while copies and the budget last
PlainStep ==
    /\ phase = "plain"
    /\ IF ~Has(out, x)
       THEN fin' = TRUE /\ phase' = "done" /\ UNCHANGED <<out, left, pos>>
       ELSE IF left > 0
            THEN out' = Del(out, IndexFrom(out, x, 1)) /\ left' = left - 1 /\ UNCHANGED <<phase, pos, fin>>
            ELSE IF Decoy
                 THEN fin' = TRUE /\ phase' = "done" /\ UNCHANGED <<out, left, pos>>
                 ELSE /\ out' = Append(out, x)
                      /\ pos' = IndexFrom(Append(out, x), x, 1)
                      /\ phase' = "hop" /\ left' = Hops
                      /\ UNCHANGED fin
    /\ UNCHANGED <<a, x>>

\* one hop: the sentinel ends the pass, a real copy is deleted and the scan resumes there
HopStep ==
    /\ phase = "hop"
    /\ IF pos = Len(out)
       THEN out' = SubSeq(out, 1, Len(out) - 1) /\ fin' = TRUE /\ phase' = "done" /\ UNCHANGED <<left, pos>>
       ELSE IF left > 0
            THEN /\ out' = Del(out, pos)
                 /\ pos' = IndexFrom(Del(out, pos), x, pos)
                 /\ left' = left - 1
                 /\ UNCHANGED <<phase, fin>>
            ELSE /\ out' = SubSeq(out, 1, pos - 1) \o SelectSeq(SubSeq(out, pos, Len(out) - 1), LAMBDA y : y # x)
                 /\ fin' = TRUE /\ phase' = "done"
                 /\ UNCHANGED <<left, pos>>
    /\ UNCHANGED <<a, x>>

Done == fin /\ UNCHANGED vars

Next == PlainStep \/ HopStep \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(PlainStep \/ HopStep)

-----------------------------------------------------------------------------
TypeOK == a \in Inputs /\ x \in Vals /\ fin \in BOOLEAN /\ Len(out) <= MaxLen + 1

\* removing copies of x never changes the filtered list; while hopping, nothing before pos
\* is x and the sentinel is the last item
FilterKept == ~Decoy => Oracle(IF phase = "hop" THEN SubSeq(out, 1, Len(out) - 1) ELSE out, x) = Oracle(a, x)
HopClean == phase = "hop" => /\ out[Len(out)] = x
                             /\ pos \in 1..Len(out) /\ out[pos] = x
                             /\ \A q \in 1..(pos - 1) : out[q] # x

FinalCorrect == fin => out = Oracle(a, x)

Terminates == <>fin
=============================================================================
