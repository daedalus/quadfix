------------------------------ MODULE Josephus ------------------------------
(***************************************************************************)
(* josephus_recurrence from library.toml as a state machine, checked       *)
(* against the `josephus` specification (oracle_josephus) for the fixed    *)
(* circle size N and step K (scalar constants; the cfg parser rejects      *)
(* sequence literals).                                                     *)
(*                                                                         *)
(*   j = 1; m = 2                                                          *)
(*   while m <= N:                                                         *)
(*       j = (j + K - 1) % m + 1                                           *)
(*       m = m + 1                                                         *)
(*   result = j                                                              *)
(*                                                                         *)
(* J(m) is the survivor's 1-based label among m people: eliminating every  *)
(* K-th person shifts the survivor of the (m-1)-subgame by K-1 positions,  *)
(* modulo m. The oracle below is that recurrence, written recursively.     *)
(*                                                                         *)
(* Decoy = TRUE is josephus_off_by_one_decoy ((J + K) % m instead of        *)
(* (J + K - 1) % m): FinalCorrect then checks the decoy recurrence against *)
(* the oracle. With N = 2, K = 1 the decoy gives 1, the oracle 2: TLC       *)
(* should report a violation (Josephus_decoy.cfg).                         *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS N, K, Decoy

RECURSIVE J(_)
J(m) == IF m <= 1 THEN 1 ELSE ((J(m - 1) + K - 1) % m) + 1

RECURSIVE JD(_)
JD(m) == IF m <= 1 THEN 1 ELSE ((JD(m - 1) + K) % m) + 1

VARIABLES m, j, result, pc
vars == <<m, j, result, pc>>

Init ==
    /\ m = 2
    /\ j = 1
    /\ result = 0
    /\ pc = "run"

Step ==
    /\ pc = "run"
    /\ IF m > N
       THEN /\ pc' = "done"
            /\ result' = j
            /\ UNCHANGED <<m, j>>
       ELSE /\ j' = ((j + K - 1) % m) + 1
            /\ m' = m + 1
            /\ UNCHANGED <<result, pc>>

Done == pc = "done" /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ m \in 2..N + 1
    /\ j \in 1..N + 1
    /\ result \in 0..N + 1
    /\ pc \in {"run", "done"}

\* Same survivor as the oracle; under Decoy the off-by-one recurrence.
FinalCorrect ==
    pc = "done" =>
        IF Decoy
        THEN JD(N) = J(N)
        ELSE result = J(N)

\* The subgame size never passes the circle size.
Bounded == m <= N + 1

Terminates == <>(pc = "done")
=============================================================================
