-------------------------------- MODULE Coarse --------------------------------
(***************************************************************************)
(* lev_coarse_blockdiff from library.toml as a state machine, checked      *)
(* against the `levenshtein_coarse` specification on every pair of inputs  *)
(* of length <= MaxLen over Alpha.                                         *)
(*                                                                         *)
(*   def lev_coarse_blockdiff(a, b):                                       *)
(*       n = max(len(a), len(b))                                           *)
(*       return sum(1 for s in range(0, n, 64)                             *)
(*                  if a[s : s + 64] != b[s : s + 64])                     *)
(*                                                                         *)
(* The block size is the constant Block (64 in Python, 2 here so that      *)
(* inputs span several blocks); slicing works the same for any size.       *)
(*                                                                         *)
(* LenA = FALSE is lev_coarse_blockdiff.                                   *)
(* LenA = TRUE  is lev_coarse_nooffset_decoy (return len(a))               *)
(* (Coarse_decoy.cfg).                                                     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Alpha, MaxLen, Block, LenA

Inputs == UNION { [1..n -> Alpha] : n \in 0..MaxLen }

Max(x, y) == IF x >= y THEN x ELSE y
Min(x, y) == IF x <= y THEN x ELSE y

\* Python s[lo : lo + Block] for a 0-based lo.
Slice(s, lo) == SubSeq(s, lo + 1, Min(lo + Block, Len(s)))

\* oracle_levenshtein_coarse, position by position: block k differs iff
\* some position in it is in one input only, or holds different symbols.
Differs(a, b, k) ==
    \E q \in (k * Block + 1)..((k + 1) * Block) :
        \/ (q <= Len(a)) # (q <= Len(b))
        \/ q <= Len(a) /\ q <= Len(b) /\ a[q] # b[q]
NBlocks(a, b) == (Max(Len(a), Len(b)) + Block - 1) \div Block
Oracle(a, b) == Cardinality({ k \in 0..(NBlocks(a, b) - 1) : Differs(a, b, k) })

VARIABLES a, b, s, total, pc
vars == <<a, b, s, total, pc>>

Init ==
    /\ a \in Inputs
    /\ b \in Inputs
    /\ s = 0
    /\ total = 0
    /\ pc = IF LenA THEN "lena" ELSE "scan"

\* The decoy: return len(a).
LenAStep ==
    /\ pc = "lena"
    /\ total' = Len(a)
    /\ pc' = "done"
    /\ UNCHANGED <<a, b, s>>

\* One block of the generator.
Scan ==
    /\ pc = "scan"
    /\ IF s < Max(Len(a), Len(b))
       THEN /\ total' = total + (IF Slice(a, s) # Slice(b, s) THEN 1 ELSE 0)
            /\ s' = s + Block
            /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED <<s, total>>
    /\ UNCHANGED <<a, b>>

Done == pc = "done" /\ UNCHANGED vars

Next == LenAStep \/ Scan \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(LenAStep \/ Scan)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ b \in Inputs
    /\ s \in 0..(MaxLen + Block)
    /\ total \in 0..MaxLen
    /\ pc \in {"lena", "scan", "done"}

FinalCorrect == pc = "done" => total = Oracle(a, b)

\* total counts the differing blocks before s.
PrefixCorrect ==
    pc = "scan" =>
        total = Cardinality({ k \in 0..(s \div Block - 1) : Differs(a, b, k) })

\* One step per block: ceil(max(len) / Block) steps.
Linear == s \div Block <= NBlocks(a, b)

Terminates == <>(pc = "done")
=============================================================================
