------------------------------ MODULE TraceGuard ------------------------------
(***************************************************************************)
(* The harness's tracer and stdio protocol around a call into user code:   *)
(* trace_run saves stdio, sys.settrace(tracer), runs the call, and in its  *)
(* finally sys.settrace(prev), then restore_stdio. line_cost is the        *)
(* tracer half; analysis._fastest_call the same shape with the roles       *)
(* swapped (settrace(None) in the try; restore_stdio, then gc and the      *)
(* tracer, in the finally).                                                *)
(*                                                                         *)
(* An outer alarm (pytest-timeout, the caller's SIGALRM) may come due at   *)
(* any time; Python handles it at the next check point as an exception     *)
(* the harness re-raises. sys.settrace is a slow C call (from 3.12 it      *)
(* re-instruments loaded code), so an alarm due during it is handled as    *)
(* it returns: at "gap" after settrace(tracer), at "ugap" after            *)
(* settrace(prev).                                                         *)
(*                                                                         *)
(* InstallInTry = TRUE: settrace(tracer) inside the try. FALSE is the old  *)
(* order, whose leaked tracer ran the next test under a spent line budget  *)
(* (TraceGuard_decoy.cfg, violates TracerRestored). NestedFinally = TRUE:  *)
(* restore_stdio in a finally of its own. FALSE is the old flat finally,   *)
(* which left sys.stdout on stderr (TraceGuard_flat_decoy.cfg, violates    *)
(* StdioRestored).                                                         *)
(*                                                                         *)
(* Not modelled: one-bytecode steps with no slow call (save_stdio's return *)
(* into the try, the call's end into the finally).                         *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS InstallInTry, NestedFinally

\* save: save_stdio(); install: settrace(tracer); gap: it returned; body: the
\* call; untrace: settrace(prev); ugap: it returned; unstdio: restore_stdio
After(p) == CASE p = "save" -> "install"
              [] p = "install" -> "gap"
              [] p = "gap" -> "body"
              [] p = "body" -> "untrace"
              [] p = "untrace" -> "ugap"
              [] p = "ugap" -> "unstdio"
              [] p = "unstdio" -> "done"

\* where a handled alarm unwinds through the finally instead of escaping
Guarded == IF InstallInTry THEN {"gap", "body"} ELSE {"body"}

VARIABLES pc, tracer, stdio, alarm
vars == <<pc, tracer, stdio, alarm>>

Init ==
    /\ pc = "save"
    /\ tracer = "outer"
    /\ stdio = "caller"
    /\ alarm = "none"

\* run the next statement
Step ==
    /\ pc # "done"
    /\ pc' = After(pc)
    /\ tracer' = CASE pc = "install" -> "ours"
                   [] pc = "untrace" -> "outer"
                   [] OTHER -> tracer
    /\ stdio' = CASE pc = "save" -> "redirected"
                  [] pc = "unstdio" -> "caller"
                  [] OTHER -> stdio
    /\ UNCHANGED alarm

\* the alarm comes due (at most once)
Due ==
    /\ alarm = "none" /\ pc # "done"
    /\ alarm' = "pending"
    /\ UNCHANGED <<pc, tracer, stdio>>

\* handled at a check point: inside the try it unwinds through the finally,
\* inside the finally through a nested finally, otherwise it escapes
Handle ==
    /\ alarm = "pending"
    /\ pc \in {"gap", "body", "ugap"}
    /\ alarm' = "handled"
    /\ pc' = CASE pc = "ugap" -> (IF NestedFinally THEN "unstdio" ELSE "done")
               [] OTHER -> (IF pc \in Guarded THEN "untrace" ELSE "done")
    /\ UNCHANGED <<tracer, stdio>>

Next == Step \/ Due \/ Handle \/ (pc = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ pc \in {"save", "install", "gap", "body", "untrace", "ugap", "unstdio", "done"}
    /\ tracer \in {"outer", "ours"}
    /\ stdio \in {"caller", "redirected"}
    /\ alarm \in {"none", "pending", "handled"}

\* however the call ends, the caller's tracer is back
TracerRestored == pc = "done" => tracer = "outer"

\* however the call ends, the caller's streams are back
StdioRestored == pc = "done" => stdio = "caller"

\* the harness tracer runs only around the call
OursOnlyInside == tracer = "ours" => pc \in {"gap", "body", "untrace"}

Terminates == <>(pc = "done")
=============================================================================
