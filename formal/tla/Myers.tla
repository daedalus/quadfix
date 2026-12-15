-------------------------------- MODULE Myers --------------------------------
(***************************************************************************)
(* lev_myers_bitparallel and sim_myers_normalised from library.toml as a   *)
(* state machine, checked against the `levenshtein` and                    *)
(* `levenshtein_similarity` specifications on every pair of inputs of      *)
(* length <= MaxLen over Alpha.                                            *)
(*                                                                         *)
(*   if a == b: return 0             # similarity: if not a and not b: 1.0 *)
(*   if len(a) == 0: return len(b)   # similarity: 0.0                     *)
(*   if len(b) == 0: return len(a)   # similarity: 0.0                     *)
(*   if len(a) > len(b): a, b = b, a                                       *)
(*   n = len(a); peq = {}                                                  *)
(*   for i, c in enumerate(a): peq[c] = peq.get(c, 0) | 1 << i             *)
(*   mask = (1 << n) - 1; high = 1 << (n - 1)                              *)
(*   pv, mv, score = mask, 0, n                                            *)
(*   for c in b:                                                           *)
(*       eq = peq.get(c, 0)                                                *)
(*       xv = eq | mv                                                      *)
(*       xh = (((eq & pv) + pv) ^ pv) | eq                                 *)
(*       ph = mv | (~(xh | pv) & mask)                                     *)
(*       mh = pv & xh                                                      *)
(*       if ph & high: score += 1                                          *)
(*       elif mh & high: score -= 1                                        *)
(*       ph = ((ph << 1) | 1) & mask                                       *)
(*       mh = (mh << 1) & mask                                             *)
(*       pv = mh | (~(xv | ph) & mask)                                     *)
(*       mv = ph & xv                                                      *)
(*   return score                    # similarity: 1 - score / max_len     *)
(*                                                                         *)
(* Python ints are unbounded, so the bit operations are defined on Nat;   *)
(* `~y & mask` is mask XOR (y & mask). The similarity is the fraction      *)
(* simNum / simDen (no floats).                                            *)
(*                                                                         *)
(* Mode = "myers"  is both replacements (Myers.cfg).                       *)
(* Mode = "frozen" is lev_myers_wrong_sign_decoy: the score is never       *)
(*   updated (Myers_decoy.cfg).                                            *)
(* Mode = "mindiv" is the bug of sim_leftright_swap_decoy: it divides by the     *)
(*   shorter length (Myers_sim_decoy.cfg).                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Alpha, MaxLen, Mode

Inputs == UNION { [1..n -> Alpha] : n \in 0..MaxLen }

\* Bitwise operations on naturals.
RECURSIVE BAnd(_, _)
BAnd(x, y) ==
    IF x = 0 \/ y = 0 THEN 0
    ELSE 2 * BAnd(x \div 2, y \div 2) + (x % 2) * (y % 2)
BOr(x, y) == x + y - BAnd(x, y)
BXor(x, y) == x + y - 2 * BAnd(x, y)
NotMask(y, m) == BXor(m, BAnd(y, m))
Bit(x, p) == (x \div (2 ^ p)) % 2

Min3(x, y, z) ==
    IF x <= y /\ x <= z THEN x ELSE IF y <= z THEN y ELSE z

\* The Levenshtein DP, column by column: Col(p, t, j)[i] is the distance
\* between p[1..i] and t[1..j]. This is the oracle (oracle_levenshtein).
RECURSIVE Col(_, _, _)
Col(p, t, j) ==
    IF j = 0 THEN [i \in 0..Len(p) |-> i]
    ELSE LET prev == Col(p, t, j - 1)
             RECURSIVE Cell(_)
             Cell(i) ==
                 IF i = 0 THEN j
                 ELSE Min3(prev[i] + 1, Cell(i - 1) + 1,
                           prev[i - 1] + (IF p[i] = t[j] THEN 0 ELSE 1))
         IN [i \in 0..Len(p) |-> Cell(i)]

Lev(p, t) == Col(p, t, Len(t))[Len(p)]
Longest(x, y) == IF Len(x) >= Len(y) THEN Len(x) ELSE Len(y)
Shortest(x, y) == IF Len(x) <= Len(y) THEN Len(x) ELSE Len(y)

VARIABLES a, b, p, t, peq, mask, high, pv, mv, score, j, dist, simNum, simDen, pc
vars == <<a, b, p, t, peq, mask, high, pv, mv, score, j, dist, simNum, simDen, pc>>

\* peq[c]: bit i-1 set iff p[i] = c (peq.get(c, 0) for c not in p).
Peq(s) == [c \in Alpha |-> LET RECURSIVE Bits(_)
                               Bits(i) == IF i = 0 THEN 0
                                          ELSE Bits(i - 1) + (IF s[i] = c THEN 2 ^ (i - 1) ELSE 0)
                           IN Bits(Len(s))]

Init ==
    /\ a \in Inputs
    /\ b \in Inputs
    /\ p = IF Len(a) > Len(b) THEN b ELSE a
    /\ t = IF Len(a) > Len(b) THEN a ELSE b
    /\ peq = Peq(p)
    /\ mask = 2 ^ Len(p) - 1
    /\ high = IF Len(p) > 0 THEN 2 ^ (Len(p) - 1) ELSE 0
    /\ pv = mask
    /\ mv = 0
    /\ score = Len(p)
    /\ j = 1
    /\ dist = 0
    /\ simNum = 0
    /\ simDen = 1
    /\ pc = "scan"

\* One iteration of `for c in b` (the frozen decoy skips the score update).
Scan ==
    /\ pc = "scan"
    /\ j <= Len(t)
    /\ Len(p) > 0
    /\ LET eq == peq[t[j]]
           xv == BOr(eq, mv)
           xh == BOr(BXor(BAnd(eq, pv) + pv, pv), eq)
           ph0 == BOr(mv, NotMask(BOr(xh, pv), mask))
           mh0 == BAnd(pv, xh)
           ph == BAnd(2 * ph0 + 1, mask)
           mh == BAnd(2 * mh0, mask)
       IN /\ score' = CASE Mode = "frozen" -> score
                        [] BAnd(ph0, high) # 0 -> score + 1
                        [] BAnd(mh0, high) # 0 -> score - 1
                        [] OTHER -> score
          /\ pv' = BOr(mh, NotMask(BOr(xv, ph), mask))
          /\ mv' = BAnd(ph, xv)
    /\ j' = j + 1
    /\ UNCHANGED <<a, b, p, t, peq, mask, high, dist, simNum, simDen, pc>>

\* The early returns, or the result after the scan.
Finish ==
    /\ pc = "scan"
    /\ j > Len(t) \/ Len(p) = 0
    /\ dist' = CASE a = b -> 0
                 [] Len(a) = 0 -> Len(b)
                 [] Len(b) = 0 -> Len(a)
                 [] OTHER -> score
    /\ LET den == IF Mode = "mindiv" THEN Shortest(a, b) ELSE Longest(a, b)
       IN CASE Len(a) = 0 /\ Len(b) = 0 -> simNum' = 1 /\ simDen' = 1
            [] Len(a) = 0 \/ Len(b) = 0 -> simNum' = 0 /\ simDen' = 1
            [] OTHER -> simNum' = den - score /\ simDen' = den
    /\ pc' = "done"
    /\ UNCHANGED <<a, b, p, t, peq, mask, high, pv, mv, score, j>>

Done == pc = "done" /\ UNCHANGED vars

Next == Scan \/ Finish \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Scan \/ Finish)

-----------------------------------------------------------------------------
TypeOK ==
    /\ a \in Inputs
    /\ b \in Inputs
    /\ j \in 1..(MaxLen + 1)
    /\ pv \in 0..mask
    /\ mv \in 0..mask
    /\ pc \in {"scan", "done"}

\* The distance equals the DP.
DistCorrect == pc = "done" => dist = Lev(a, b)

\* The similarity equals 1 - dist / max_len (1 when both are empty), compared
\* as fractions.
SimCorrect ==
    pc = "done" =>
        IF Len(a) = 0 /\ Len(b) = 0 THEN simNum = simDen
        ELSE simNum * Longest(a, b) = (Longest(a, b) - Lev(a, b)) * simDen

\* Myers' invariant: after j - 1 text symbols, score is the DP entry in the
\* last row, and bit i-1 of pv (mv) is set iff the vertical delta
\* D[i][j-1] - D[i-1][j-1] is +1 (-1).
VerticalDeltas ==
    (Mode = "myers" /\ pc = "scan") =>
        LET col == Col(p, t, j - 1) IN
        /\ score = col[Len(p)]
        /\ \A i \in 1..Len(p) :
              /\ Bit(pv, i - 1) = (IF col[i] - col[i - 1] = 1 THEN 1 ELSE 0)
              /\ Bit(mv, i - 1) = (IF col[i] - col[i - 1] = -1 THEN 1 ELSE 0)

\* The symmetry the swap relies on.
Symmetric == pc = "done" => Lev(a, b) = Lev(b, a)

\* One scan step per text symbol.
Linear == j <= Len(t) + 1

Terminates == <>(pc = "done")
=============================================================================
