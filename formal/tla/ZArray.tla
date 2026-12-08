----------------------------- MODULE ZArray -----------------------------
(***************************************************************************)
(* z_function from library.toml as a state machine, checked against the    *)
(* `z_array` specification on every string of length <= MaxLen over        *)
(* {0, 1}. One seed or one character comparison per step.                  *)
(*                                                                         *)
(*   z = [0] * n; lo = hi = 0                                                *)
(*   for i in range(1, n):                                                   *)
(*       if i < hi: z[i] = min(hi - i, z[i - lo])                            *)
(*       while i + z[i] < n and s[z[i]] == s[i + z[i]]: z[i] += 1            *)
(*       if i + z[i] > hi: lo, hi = i, i + z[i]                              *)
(*   return z                                                                *)
(*                                                                         *)
(* s[p] in the comments is s[p + 1] below (TLA+ sequences start at 1), so   *)
(* array indices here stay 0-based as in the Python.                       *)
(*                                                                         *)
(* Capped = TRUE  is z_function. Capped = FALSE is z_nocap_decoy: the       *)
(* mirrored seed is copied without the `hi - i` cap (ZArray_decoy.cfg).     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxLen, Capped

Chars == {0, 1}

Strings == UNION { [1..n -> Chars] : n \in 0..MaxLen }

Min(x, y) == IF x < y THEN x ELSE y

\* longest common prefix of s and s[p..], by definition (0-based p)
Lcp(s, p) == CHOOSE k \in 0..(Len(s) - p) :
                /\ \A d \in 0..(k - 1) : s[d + 1] = s[p + d + 1]
                /\ (p + k = Len(s) \/ s[k + 1] # s[p + k + 1])

ZValue(s, p) == IF p = 0 THEN 0 ELSE Lcp(s, p)

VARIABLES s, z, i, lo, hi, zi, phase, cmp
vars == <<s, z, i, lo, hi, zi, phase, cmp>>

n == Len(s)

Init ==
    /\ s \in Strings
    /\ z = [p \in 0..(MaxLen - 1) |-> 0]
    /\ i = 1
    /\ lo = 0
    /\ hi = 0
    /\ zi = 0
    /\ phase = "seed"
    /\ cmp = 0

Seed ==
    /\ i < n /\ phase = "seed"
    /\ zi' = IF i < hi
             THEN (IF Capped THEN Min(hi - i, z[i - lo]) ELSE z[i - lo])
             ELSE 0
    /\ phase' = "extend"
    /\ UNCHANGED <<s, z, i, lo, hi, cmp>>

Extend ==
    /\ i < n /\ phase = "extend"
    /\ IF i + zi < n /\ s[zi + 1] = s[i + zi + 1]
       THEN /\ zi' = zi + 1
            /\ cmp' = cmp + 1
            /\ UNCHANGED <<z, i, lo, hi, phase>>
       ELSE /\ z' = [z EXCEPT ![i] = zi]
            /\ IF i + zi > hi THEN lo' = i /\ hi' = i + zi ELSE UNCHANGED <<lo, hi>>
            /\ i' = i + 1
            /\ phase' = "seed"
            /\ UNCHANGED <<zi, cmp>>
    /\ UNCHANGED s

Done == i >= n /\ UNCHANGED vars

Next == Seed \/ Extend \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Seed \/ Extend)

-----------------------------------------------------------------------------
TypeOK ==
    /\ s \in Strings
    /\ phase \in {"seed", "extend"}
    /\ lo \in 0..MaxLen
    /\ hi \in 0..MaxLen

\* every z already stored is the true longest common prefix with s
ZIsOracle == \A p \in 1..(i - 1) : z[p] = Lcp(s, p)

\* amortized O(n): every successful comparison moves hi right
CmpBound == cmp <= n

FinalCorrect ==
    (i >= n) => \A p \in 0..(n - 1) : z[p] = ZValue(s, p)

Terminates == <>(i >= n)
=============================================================================

