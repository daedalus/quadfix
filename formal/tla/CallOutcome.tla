----------------------------- MODULE CallOutcome -----------------------------
(***************************************************************************)
(* How --run turns the way a call into user code ends into a behaviour:   *)
(* load_target / _run_module (import), trace_run and run_safe (calls) and  *)
(* analyze_program's `except KeyboardInterrupt: raise` /                   *)
(* `except BaseException` around the import.                               *)
(*                                                                         *)
(* A call ends one of five ways:                                           *)
(*   "ret"       returns                                                   *)
(*   "exc"       raises an Exception subclass                              *)
(*   "exit"      sys.exit() -> SystemExit (a BaseException)                *)
(*   "interrupt" KeyboardInterrupt (Ctrl-C, the user's)                    *)
(*   "budget"    BudgetExceeded (line budget / wall clock)                 *)
(*                                                                         *)
(* CallCatch is what trace_run / run_safe catch (CALL_ERRORS), ImportCatch *)
(* what _run_module's run() records as the module's failure. BudgetExceeded*)
(* is always caught by trace_run and is `unknown`.                         *)
(*                                                                         *)
(*   import ends "ret"            -> module loaded                         *)
(*   in ImportCatch               -> recorded, re-raised: import error     *)
(*   "budget"                     -> import error                          *)
(*   in CallCatch, not recorded   -> trace_run swallows it: the module     *)
(*                                   counts as loaded, half-run            *)
(*   "interrupt" (not caught)     -> quadfix stops                         *)
(*   anything else                -> analyze's BaseException: import error *)
(*                                                                         *)
(* What is checked:                                                        *)
(*  - NeverKilled: no call ends quadfix except Ctrl-C (it always reports); *)
(*  - NoHalfModule: a module loads only if its top level returned;        *)
(*  - BehaviourExact: each recorded behaviour is the classification of     *)
(*    how the call ended (raise names the exception, budget is unknown);   *)
(*  - InterruptNotSwallowed: Ctrl-C is never recorded as a behaviour;      *)
(*  - termination.                                                         *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS CallCatch, ImportCatch, MaxCalls

Ends == {"ret", "exc", "exit", "interrupt", "budget"}

Classify(e) ==
    CASE e = "ret"       -> "ok"
      [] e = "exc"       -> "raise Exception"
      [] e = "exit"      -> "raise SystemExit"
      [] e = "interrupt" -> "raise KeyboardInterrupt"
      [] e = "budget"    -> "unknown"

VARIABLES phase, loaded, importEnd, ends, results
vars == <<phase, loaded, importEnd, ends, results>>

Init ==
    /\ phase = "import"
    /\ loaded = FALSE
    /\ importEnd = "none"
    /\ ends = <<>>
    /\ results = <<>>

\* Innermost handler first, as in the code: run() records ImportCatch,
\* trace_run catches CallCatch and BudgetExceeded, analyze re-raises
\* KeyboardInterrupt and reports any other BaseException.
Import(e) ==
    /\ phase = "import"
    /\ importEnd' = e
    /\ IF e = "ret" \/ (e \in CallCatch /\ e \notin ImportCatch)
       THEN loaded' = TRUE /\ phase' = "calls"     \* the second case is half-run
       ELSE IF e \in ImportCatch \/ e = "budget" \/ e # "interrupt"
       THEN phase' = "report" /\ UNCHANGED loaded  \* import error
       ELSE phase' = "interrupted" /\ UNCHANGED loaded
    /\ UNCHANGED <<ends, results>>

\* trace_run / run_safe: `except BudgetExceeded`, `except CALL_ERRORS`.
Call(e) ==
    /\ phase = "calls" /\ Len(results) < MaxCalls
    /\ ends' = Append(ends, e)
    /\ IF e \in CallCatch \cup {"ret", "budget"}
       THEN results' = Append(results, Classify(e)) /\ UNCHANGED phase
       ELSE IF e = "interrupt"
       THEN phase' = "interrupted" /\ UNCHANGED results
       ELSE phase' = "killed" /\ UNCHANGED results   \* escapes: no report
    /\ UNCHANGED <<loaded, importEnd>>

Report ==
    /\ phase = "calls" /\ Len(results) = MaxCalls
    /\ phase' = "report"
    /\ UNCHANGED <<loaded, importEnd, ends, results>>

Done == phase \in {"report", "interrupted", "killed"}

Next ==
    \/ \E e \in Ends : Import(e)
    \/ \E e \in Ends : Call(e)
    \/ Report
    \/ (Done /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next /\ ~Done)

-----------------------------------------------------------------------------
TypeOK ==
    /\ phase \in {"import", "calls", "report", "interrupted", "killed"}
    /\ loaded \in BOOLEAN
    /\ importEnd \in Ends \cup {"none"}
    /\ ends \in Seq(Ends) /\ Len(ends) <= MaxCalls
    /\ Len(results) <= MaxCalls

NeverKilled == phase # "killed"

NoHalfModule == loaded => importEnd = "ret"

\* The k-th recorded behaviour classifies how the k-th call ended.
BehaviourExact == \A k \in 1..Len(results) : results[k] = Classify(ends[k])

InterruptNotSwallowed ==
    /\ \A k \in 1..Len(ends) : ends[k] = "interrupt" => phase = "interrupted"
    /\ importEnd = "interrupt" => phase = "interrupted"

Terminates == <>Done
=============================================================================
