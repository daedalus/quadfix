------------------------------ MODULE RabinKarp --------------------------------
(***************************************************************************)
(* substr_rolling from library.toml as a state machine, checked against   *)
(* the `substring_all` specification (oracle_substring_all) on the fixed   *)
(* text <<T1, T2, T3, T4>> and pattern <<Q1, Q2>>: every start with       *)
(* text[i:i+2] = pat, overlapping included.                                *)
(*                                                                         *)
(*   ph = (Q1 * B + Q2) mod M    (pattern hash, m = 2)                     *)
(*   wh = (T1 * B + T2) mod M    (first window hash)                        *)
(*   for i in 0..3: emit i when wh = ph and the slice verifies;           *)
(*       roll: wh = (wh - T_i * B) * B + T_(i+2) mod M                     *)
(*                                                                         *)
(* The modulus M is prime and B < M; the arithmetic is exact TLA+ integers,*)
(* so a hash equality at i holds iff the modelled polynomial matches —     *)
(* with these constants every collision is also a real match. The slice    *)
(* verify is folded into the emission condition.                           *)
(*                                                                         *)
(* NoVerify = TRUE is substr_hash_decoy (emit on hash equality without the  *)
(* slice verify): on <<2, 2>> / <<3, 3>> the hashes collide (2 + 2 = 3 + 3 *)
(* is false, but both are 4 mod 2 with B = 1, M = 2), so the decoy emits   *)
(* a start the oracle does not. TLC should report a FinalCorrect           *)
(* violation (RabinKarp_decoy.cfg).                                        *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS NoVerify, B, M, Q1, Q2, T1, T2, T3, T4

Text == <<T1, T2, T3, T4>>
Pat == <<Q1, Q2>>

\* oracle_substring_all: every start of the pattern in the text
OracleStarts == {i \in 1..3 : Text[i] = Q1 /\ Text[i + 1] = Q2}

\* polynomial hash of a two-symbol window starting at i
WinHash(i) == (Text[i] * B + Text[i + 1]) % M
PatHash == (Q1 * B + Q2) % M

\* does the window at i really match the pattern?
MatchAt(i) == Text[i] = Q1 /\ Text[i + 1] = Q2

VARIABLES i, wh, out, pc
vars == <<i, wh, out, pc>>

Init ==
    /\ i = 1
    /\ wh = WinHash(i)
    /\ out = {}
    /\ pc = "scan"

Step ==
    /\ pc = "scan"
    /\ IF i > 3
       THEN /\ pc' = "done"
            /\ UNCHANGED <<i, wh, out>>
       ELSE /\ out' =
                IF wh = PatHash /\ (NoVerify \/ MatchAt(i))
                THEN out \cup {i}
                ELSE out
            /\ IF i < 3
               THEN /\ i' = i + 1
                    /\ wh' = ((wh - Text[i] * B) * B + Text[i + 2]) % M
               ELSE /\ i' = 4 /\ UNCHANGED wh
            /\ UNCHANGED pc

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 1..4
    /\ wh \in 0..M - 1
    /\ out \subseteq 1..3
    /\ pc \in {"scan", "done"}

\* the rolling hash stays the true window hash after every roll
HashCorrect == i <= 3 => wh = WinHash(i)

\* emitted starts are exactly the oracle's
FinalCorrect ==
    pc = "done" => out = OracleStarts

\* the window index never passes the text
Bounded == i <= 4

Terminates == <>(pc = "done")
=============================================================================
