------------------------------ MODULE TraceGuard ------------------------------
(***************************************************************************)
(* trace_run's and line_cost's tracer protocol: prev = sys.gettrace(),     *)
(* sys.settrace(tracer), the call, and sys.settrace(prev) in a finally.    *)
(* An outer alarm (pytest-timeout, the caller's SIGALRM) may come due at   *)
(* any time; Python handles it at the next check point as an exception    *)
(* neither handler catches. sys.settrace is a slow C call (from 3.12 it    *)
(* re-instruments loaded code), so an alarm due during it is handled at    *)
(* "gap": after settrace returns, before the next statement.               *)
(*                                                                         *)
(* InstallInTry = TRUE is the code: the gap lies inside the try. FALSE is  *)
(* the old order, settrace before the try, whose leaked tracer ran the     *)
(* next test under a spent line budget: TLC should report a violation of   *)
(* TracerRestored (TraceGuard_decoy.cfg).                                  *)
(*                                                                         *)
(* Not modelled: the one-bytecode step from the call's end into the        *)
(* finally (no slow call there), and the rest of the finally after         *)
(* settrace(prev) (restore_stdio: StdioGuard).                             *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS InstallInTry

\* save: prev = gettrace(); install: settrace(tracer); gap: settrace returned;
\* body: the traced call; finally: settrace(prev)
Steps == <<"save", "install", "gap", "body", "finally", "done">>
Next_(p) == CASE p = "save" -> "install"
              [] p = "install" -> "gap"
              [] p = "gap" -> "body"
              [] p = "body" -> "finally"
              [] p = "finally" -> "done"

\* where a handled alarm jumps to the finally instead of escaping
Guarded == IF InstallInTry THEN {"gap", "body"} ELSE {"body"}

VARIABLES pc, tracer, alarm
vars == <<pc, tracer, alarm>>

Init ==
    /\ pc = "save"
    /\ tracer = "outer"
    /\ alarm = "none"

\* run the next statement
Step ==
    /\ pc # "done"
    /\ pc' = Next_(pc)
    /\ tracer' = CASE pc = "install" -> "ours"
                   [] pc = "finally" -> "outer"
                   [] OTHER -> tracer
    /\ UNCHANGED alarm

\* the alarm comes due (at most once)
Due ==
    /\ alarm = "none" /\ pc # "done"
    /\ alarm' = "pending"
    /\ UNCHANGED <<pc, tracer>>

\* handled at a check point: inside the try it unwinds through the finally,
\* outside it escapes with the tracer as it is
Handle ==
    /\ alarm = "pending"
    /\ pc \in {"install", "gap", "body"}
    /\ alarm' = "handled"
    /\ pc' = IF pc \in Guarded THEN "finally" ELSE "done"
    /\ UNCHANGED tracer

Next == Step \/ Due \/ Handle \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ pc \in {"save", "install", "gap", "body", "finally", "done"}
    /\ tracer \in {"outer", "ours"}
    /\ alarm \in {"none", "pending", "handled"}

\* however the call ends, the caller's tracer is back
TracerRestored == pc = "done" => tracer = "outer"

\* the harness tracer runs only around the call
OursOnlyInside == tracer = "ours" => pc \in {"gap", "body", "finally"}

Terminates == <>(pc = "done")
=============================================================================
