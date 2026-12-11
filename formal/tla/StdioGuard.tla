----------------------------- MODULE StdioGuard -----------------------------
(***************************************************************************)
(* The stdio guard of targets.py (save_stdio / restore_stdio) around every *)
(* call into user code under --run.                                        *)
(*                                                                         *)
(*   between calls: the harness may move fd 0..2 (pytest capture, dup2)    *)
(*   save_stdio:    for each open fd, record the file it names; renew the  *)
(*                  private copy if it no longer names that file           *)
(*   the call:      user code may close any fd it can name, point an fd at *)
(*                  another file (dup2, `open` landing on it) or rebind    *)
(*                  sys.stdout                                             *)
(*   restore_stdio: streams reset; each fd open at save that no longer     *)
(*                  names its file gets dup2(copy, fd)                     *)
(*                                                                         *)
(* Files are identities ((st_dev, st_ino) in the code). An fd is mapped to *)
(* the file it names or NoFile when closed. copy[fd] is the file the       *)
(* private copy of fd names, NoFile when it was closed under the guard.    *)
(*                                                                         *)
(* Constants pick the variant:                                             *)
(*   Guard     = FALSE: no save/restore (quadfix before the fix)           *)
(*   LowCopies = TRUE:  copies at the lowest free fds (os.dup), which a    *)
(*                      target handed small ints closes                    *)
(*   Renew     = FALSE: the copy is taken once and never renewed           *)
(*                                                                         *)
(* What is checked:                                                        *)
(*  - HarnessKeepsStdio: between calls every fd the harness set names the *)
(*    file the harness set, and every stream object is the harness's;     *)
(*  - NoCrash: restore never dup2s from a closed copy (EBADF);             *)
(*  - CopyMatchesSave: during a call each copy names the file saved for    *)
(*    its fd (until the user reaches it);                                  *)
(*  - termination.                                                         *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS Files, NoFile, MaxCalls, MaxMoves, MaxUserSteps, Guard, LowCopies, Renew

Stdio == {0, 1, 2}
Slot == Files \cup {NoFile}

VARIABLES fd, want, copy, saved, stream, phase, calls, moves, steps, crashed
vars == <<fd, want, copy, saved, stream, phase, calls, moves, steps, crashed>>

Init ==
    /\ fd \in [Stdio -> Slot]          \* stdin may start closed, etc.
    /\ want = fd                       \* what the harness set each fd to
    /\ copy = [i \in Stdio |-> NoFile] \* no copy before the first save
    /\ saved = [i \in Stdio |-> NoFile]
    /\ stream = [i \in Stdio |-> "harness"]
    /\ phase = "idle"
    /\ calls = 0
    /\ moves = 0
    /\ steps = 0
    /\ crashed = FALSE

\* The harness itself redirects an fd between calls (pytest capfd, a shell).
HarnessMove(i, f) ==
    /\ phase = "idle" /\ moves < MaxMoves
    /\ fd' = [fd EXCEPT ![i] = f]
    /\ want' = [want EXCEPT ![i] = f]
    /\ moves' = moves + 1
    /\ UNCHANGED <<copy, saved, stream, phase, calls, steps, crashed>>

\* save_stdio: identity of each open fd; renew a copy that names another file.
NewCopy(i) ==
    IF fd[i] = NoFile THEN copy[i]
    ELSE IF ~Renew /\ copy[i] # NoFile THEN copy[i]
    ELSE fd[i]

Save ==
    /\ phase = "idle" /\ calls < MaxCalls
    /\ saved' = fd
    /\ copy' = IF Guard THEN [i \in Stdio |-> NewCopy(i)] ELSE copy
    /\ phase' = "call"
    /\ steps' = 0
    /\ UNCHANGED <<fd, want, stream, calls, moves, crashed>>

UserStep ==
    /\ phase = "call" /\ steps < MaxUserSteps
    /\ steps' = steps + 1
    /\ \/ \E i \in Stdio :                     \* os.close(1), open(1).close()
            /\ fd' = [fd EXCEPT ![i] = NoFile]
            /\ UNCHANGED <<copy, stream>>
       \/ \E i \in Stdio, f \in Files :        \* dup2(n, 1), open() landing on 1
            /\ fd' = [fd EXCEPT ![i] = f]
            /\ UNCHANGED <<copy, stream>>
       \/ \E i \in Stdio :                     \* sys.stdout = io.StringIO()
            /\ stream' = [stream EXCEPT ![i] = "user"]
            /\ UNCHANGED <<fd, copy>>
       \/ /\ LowCopies                         \* os.close(3): a low copy
          /\ \E i \in Stdio : copy' = [copy EXCEPT ![i] = NoFile]
          /\ UNCHANGED <<fd, stream>>
    /\ UNCHANGED <<want, saved, phase, calls, moves, crashed>>

\* restore_stdio: an fd open at save whose file changed is dup2'd back.
Changed(i) == saved[i] # NoFile /\ fd[i] # saved[i]

Restore ==
    /\ phase = "call"
    /\ IF Guard
       THEN /\ stream' = [i \in Stdio |-> "harness"]
            /\ fd' = [i \in Stdio |-> IF Changed(i) THEN copy[i] ELSE fd[i]]
            /\ crashed' = \E i \in Stdio : Changed(i) /\ copy[i] = NoFile
       ELSE UNCHANGED <<stream, fd, crashed>>
    /\ phase' = "idle"
    /\ calls' = calls + 1
    /\ UNCHANGED <<want, copy, saved, moves, steps>>

Done == phase = "idle" /\ calls = MaxCalls

Next ==
    \/ \E i \in Stdio, f \in Slot : HarnessMove(i, f)
    \/ Save \/ UserStep \/ Restore
    \/ (Done /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars /\ WF_vars(Save \/ Restore)

-----------------------------------------------------------------------------
TypeOK ==
    /\ fd \in [Stdio -> Slot] /\ want \in [Stdio -> Slot]
    /\ copy \in [Stdio -> Slot] /\ saved \in [Stdio -> Slot]
    /\ stream \in [Stdio -> {"harness", "user"}]
    /\ phase \in {"idle", "call"}
    /\ calls \in 0..MaxCalls /\ moves \in 0..MaxMoves /\ steps \in 0..MaxUserSteps
    /\ crashed \in BOOLEAN

NoCrash == ~crashed

\* What the report needs: the harness's own descriptors and stream objects.
HarnessKeepsStdio ==
    phase = "idle" =>
        \A i \in Stdio :
            /\ want[i] # NoFile => fd[i] = want[i]
            /\ stream[i] = "harness"

\* The lemma behind HarnessKeepsStdio: a copy taken at save names the saved file.
CopyMatchesSave ==
    (phase = "call" /\ Guard /\ ~LowCopies) =>
        \A i \in Stdio : saved[i] # NoFile => copy[i] = saved[i]

Terminates == <>Done
=============================================================================
