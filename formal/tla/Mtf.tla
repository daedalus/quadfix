------------------------------ MODULE Mtf ------------------------------------
(***************************************************************************)
(* mtf_index from library.toml as a state machine, checked against the     *)
(* `mtf` specification (oracle_mtf) on every input of length <= MaxLen     *)
(* over the alphabet 1..A.                                                 *)
(*                                                                         *)
(*   def mtf_index(r):                                                     *)
(*       alpha = list(range(256))                                          *)
(*       out = bytearray()                                                *)
(*       for b in r:                                                      *)
(*           i = alpha.index(b)                                           *)
(*           out.append(i)                                                *)
(*           alpha.insert(0, alpha.pop(i))                                 *)
(*       return bytes(out)                                                *)
(*                                                                         *)
(* The alphabet is modelled by CONSTANT A (1..A, front first) instead of  *)
(* range(256), so TLC can enumerate it; ranks are 0-based as in Python,   *)
(* positions 1-based as in TLA+.                                          *)
(*                                                                         *)
(* After = FALSE is mtf_index: the rank is read before the move.          *)
(* After = TRUE  is mtf_after_decoy: the rank is read after the move, so   *)
(* every emitted rank is 0 (Mtf_decoy.cfg).                                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS A, MaxLen, After

Alphabet == 1..A
Alpha0 == [i \in 1..A |-> i]
Inputs == UNION { [1..n -> Alphabet] : n \in 0..MaxLen }

\* s without position p (1-based), one shorter.
RemoveAt(s, p) == [j \in 1..Len(s) - 1 |-> s[IF j >= p THEN j + 1 ELSE j]]

\* first position of x in the permutation alpha.
Rank(alpha, x) == CHOOSE p \in 1..Len(alpha) : alpha[p] = x

\* oracle_mtf: the ranks of s, each byte moved to the front before the next.
RECURSIVE Ranks(_, _)
Ranks(alpha, s) ==
    IF s = << >>
    THEN << >>
    ELSE LET x == Head(s)
             p == Rank(alpha, x)
         IN <<p - 1>> \o Ranks(<<x>> \o RemoveAt(alpha, p), Tail(s))

Oracle(a, m) == Ranks(Alpha0, SubSeq(a, 1, m))

VARIABLES a, i, alpha, out
vars == <<a, i, alpha, out>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ alpha = Alpha0
    /\ out = << >>

\* One loop iteration: emit the rank, then move a[i] to the front.
Step ==
    /\ i <= Len(a)
    /\ LET p == Rank(alpha, a[i])
           moved == <<a[i]>> \o RemoveAt(alpha, p)
       IN /\ alpha' = moved
          /\ out' = Append(out, IF After THEN Rank(moved, a[i]) - 1 ELSE p - 1)
    /\ i' = i + 1
    /\ UNCHANGED a

Done == i > Len(a) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ alpha \in Seq(Alphabet)
    /\ out \in Seq(0..A - 1)

\* alpha stays a permutation of the alphabet: the move keeps every element.
IsPermutation == Len(alpha) = A /\ \A x \in Alphabet : \E j \in 1..A : alpha[j] = x

\* out is the oracle's rank sequence for the prefix consumed so far.
OutCorrect == out = Oracle(a, i - 1)

FinalCorrect == i > Len(a) => out = Oracle(a, Len(a))

\* One emitted rank per consumed byte.
Bounded == Len(out) = i - 1

Terminates == <>(i > Len(a))
=============================================================================
