---------------------------- MODULE IsIsomorphic ----------------------------
(***************************************************************************)
(* is_isomorphic_dicts from library.toml as a state machine, checked       *)
(* against the `is_isomorphic` specification (oracle_is_isomorphic) on     *)
(* the fixed 3-character string <<S1, S2, S3>> and every second string     *)
(* over {0, 1} chosen in Init. Lengths are equal in the model; the          *)
(* length-mismatch case is checked in Python.                              *)
(*                                                                         *)
(*   for a, b in zip(s, t):                                                *)
(*       if a mapped: fail unless it maps to b                             *)
(*       elif b already an image: fail                                     *)
(*       else record a -> b and b -> a                                     *)
(*   result = no failure                                                   *)
(*                                                                         *)
(* Characters of s are scalar constants (the cfg parser rejects sequence   *)
(* literals); the two maps are functions over the alphabet 0..2 with -1    *)
(* for "unmapped".                                                         *)
(*                                                                         *)
(* OneWay = TRUE is is_isomorphic_one_way_decoy (forward map only):        *)
(* FinalCorrect then checks forward consistency instead of the two-sided   *)
(* pattern. With <<0, 1, 0>> and t = <<0, 0, 0>> the forward map is        *)
(* consistent (True) but the patterns differ (False): positions 0 and 1    *)
(* differ in s, agree in t. TLC should report a violation                  *)
(* (IsIsomorphic_decoy.cfg).                                               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS S1, S2, S3, OneWay

Sval(i) == CASE i = 0 -> S1 [] i = 1 -> S2 [] i = 2 -> S3 [] OTHER -> 0

\* same equality pattern in both strings
OracleIso(tv) ==
    \A i, j \in 0..2 : (Sval(i) = Sval(j)) <=> (tv[i] = tv[j])

\* forward consistency only (the one-way decoy's condition)
ForwardOk(tv) ==
    \A i, j \in 0..2 : Sval(i) = Sval(j) => tv[i] = tv[j]

VARIABLES tv, i, fwd, rev, result, pc
vars == <<tv, i, fwd, rev, result, pc>>

Init ==
    /\ tv \in [0..2 -> {0, 1}]
    /\ i = 0
    /\ fwd = [a \in 0..2 |-> -1]
    /\ rev = [b \in 0..2 |-> -1]
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF i >= 3
       THEN /\ pc' = "done"
            /\ result' = 1
            /\ UNCHANGED <<tv, i, fwd, rev>>
       ELSE LET a == Sval(i)
                b == tv[i]
            IN IF fwd[a] # -1
               THEN IF fwd[a] = b
                    THEN /\ i' = i + 1
                         /\ UNCHANGED <<tv, fwd, rev, result, pc>>
                    ELSE /\ pc' = "done"
                         /\ result' = 0
                         /\ UNCHANGED <<tv, i, fwd, rev>>
               ELSE IF rev[b] # -1 /\ ~OneWay
                    THEN /\ pc' = "done"
                         /\ result' = 0
                         /\ UNCHANGED <<tv, i, fwd, rev>>
                    ELSE /\ fwd' = [x \in 0..2 |-> IF x = a THEN b ELSE fwd[x]]
                         /\ rev' = [x \in 0..2 |-> IF x = b THEN a ELSE rev[x]]
                         /\ i' = i + 1
                         /\ UNCHANGED <<tv, result, pc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ tv \in [0..2 -> {0, 1}]
    /\ i \in 0..3
    /\ fwd \in [0..2 -> -1..1]
    /\ rev \in [0..2 -> -1..2]
    /\ result \in {0, 1}
    /\ pc \in {"run", "done"}

\* the two maps are inverses on the characters recorded so far
MapConsistent ==
    /\ \A a \in 0..2 : fwd[a] # -1 => rev[fwd[a]] = a
    /\ \A b \in 0..2 : rev[b] # -1 => fwd[rev[b]] = b

\* Same answer as the oracle; under OneWay the forward-only condition
\* must match the full pattern instead.
FinalCorrect ==
    pc = "done" =>
        IF OneWay
        THEN ForwardOk(tv) = OracleIso(tv)
        ELSE result = IF OracleIso(tv) THEN 1 ELSE 0

\* The scan never passes the end of the strings.
Bounded == i <= 3

Terminates == <>(pc = "done")
=============================================================================
