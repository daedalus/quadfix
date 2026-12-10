------------------------- MODULE PrimePairConnection -------------------------
(***************************************************************************)
(* prime_pair_connection_inverse from library.toml, checked against the     *)
(* walk of prime_pair_connection_walk for every 1 <= p1 <= MaxP1 and every  *)
(* 1 <= p2 <= MaxP2 coprime to 10.                                         *)
(*                                                                         *)
(*   step = 10 ** len(str(p1))                                             *)
(*   return -p1 * pow(step, -1, p2) % p2 * step + p1                       *)
(*                                                                         *)
(* The machine walks x = 0, 1, ... as the reference does; the closed form  *)
(* is the replacement.                                                     *)
(*                                                                         *)
(* Short = 1 inverts 10^(d - 1) instead of 10^d, which is                   *)
(* prime_pair_connection_short_power_decoy. TLC should report a violation  *)
(* (PrimePairConnection_decoy.cfg): (1, 7) gives 61, not 21.               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS MaxP1, MaxP2, Short

\* 10 ** len(str(p)) for p >= 1
RECURSIVE Step(_)
Step(p) == IF p < 10 THEN 10 ELSE 10 * Step(p \div 10)

\* pow(b, -1, m): the y in 0..m-1 with b * y = 1 (mod m); m = 1 gives 0
Inverse(b, m) == CHOOSE y \in 0..(m - 1) : (b * y) % m = 1 % m

Inverted(p1) == IF Short = 1 THEN Step(p1) \div 10 ELSE Step(p1)

\* -p1 * inverse % p2 * step + p1 (Python % is non-negative for p2 > 0, as TLA+ %)
ClosedForm(p1, p2) == ((-p1 * Inverse(Inverted(p1), p2)) % p2) * Step(p1) + p1

VARIABLES p1, p2, x, pc
vars == <<p1, p2, x, pc>>

Init ==
    /\ p1 \in 1..MaxP1
    /\ p2 \in {m \in 1..MaxP2 : m % 2 = 1 /\ m % 5 # 0}
    /\ x = 0
    /\ pc = "loop"

\* while int(str(x) + str(p1)) % p2 != 0: x += 1
Walk ==
    /\ pc = "loop"
    /\ IF (x * Step(p1) + p1) % p2 # 0
       THEN x' = x + 1 /\ UNCHANGED pc
       ELSE pc' = "done" /\ UNCHANGED x
    /\ UNCHANGED <<p1, p2>>

Done == pc = "done" /\ UNCHANGED vars

Next == Walk \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Walk)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p1 \in 1..MaxP1
    /\ p2 \in 1..MaxP2
    /\ x \in 0..(MaxP2 - 1)
    /\ pc \in {"loop", "done"}

\* no smaller x worked: the walk stays below p2 (x * 10^d runs through every residue)
NoEarlier == \A y \in 0..(x - 1) : (y * Step(p1) + p1) % p2 # 0

FinalCorrect == pc = "done" => x * Step(p1) + p1 = ClosedForm(p1, p2)

Terminates == <>(pc = "done")
=============================================================================
