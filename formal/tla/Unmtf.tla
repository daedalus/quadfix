------------------------------ MODULE Unmtf --------------------------------
(***************************************************************************)
(* unmtf_pop from library.toml as a state machine, checked against the     *)
(* `unmtf` specification (oracle_unmtf) on every input of length <= MaxLen *)
(* over the index range 1..A.                                              *)
(*                                                                         *)
(*   def unmtf_pop(r):                                                     *)
(*       alpha = list(range(256))                                          *)
(*       out = bytearray()                                                *)
(*       for i in r:                                                      *)
(*           b = alpha.pop(i)                                             *)
(*           out.append(b)                                                *)
(*           alpha.insert(0, b)                                           *)
(*       return bytes(out)                                                *)
(*                                                                         *)
(* The alphabet is modelled by CONSTANT A (1..A, front first) instead of  *)
(* range(256), so TLC can enumerate it; indices are 1-based here where     *)
(* Python's are 0-based.                                                  *)
(*                                                                         *)
(* Keep = FALSE is unmtf_pop: the selected byte leaves its slot.          *)
(* Keep = TRUE  is unmtf_keep_decoy: the byte is moved to the front but    *)
(* its old copy stays, so the alphabet grows and later indices select     *)
(* the wrong byte (Unmtf_decoy.cfg).                                       *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS A, MaxLen, Keep

Alphabet == 1..A
Alpha0 == [i \in 1..A |-> i]
Inputs == UNION { [1..n -> Alphabet] : n \in 0..MaxLen }

\* s without position p (1-based), one shorter.
RemoveAt(s, p) == [j \in 1..Len(s) - 1 |-> s[IF j >= p THEN j + 1 ELSE j]]

\* oracle_unmtf: each index selects from the recency order, which moves it
\* to the front.
RECURSIVE Decode(_, _)
Decode(alpha, s) ==
    IF s = << >>
    THEN << >>
    ELSE LET k == Head(s)
             b == alpha[k]
         IN <<b>> \o Decode(<<b>> \o RemoveAt(alpha, k), Tail(s))

Oracle(a, m) == Decode(Alpha0, SubSeq(a, 1, m))

VARIABLES a, i, alpha, out
vars == <<a, i, alpha, out>>

Init ==
    /\ a \in Inputs
    /\ i = 1
    /\ alpha = Alpha0
    /\ out = << >>

\* One loop iteration: emit the selected byte, then move it to the front.
Step ==
    /\ i <= Len(a)
    /\ LET b == alpha[a[i]]
       IN /\ out' = Append(out, b)
          /\ alpha' = IF Keep THEN <<b>> \o alpha ELSE <<b>> \o RemoveAt(alpha, a[i])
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
    /\ out \in Seq(Alphabet)

\* alpha stays a permutation of the alphabet.
IsPermutation == Len(alpha) = A /\ \A x \in Alphabet : \E j \in 1..A : alpha[j] = x

\* out is the oracle's decoding of the prefix consumed so far.
OutCorrect == out = Oracle(a, i - 1)

FinalCorrect == i > Len(a) => out = Oracle(a, Len(a))

\* One emitted byte per consumed index.
Bounded == Len(out) = i - 1

Terminates == <>(i > Len(a))
=============================================================================
