------------------------------ MODULE AffinePrefix ------------------------------
(***************************************************************************)
(* ap_anchor from library.toml as a state machine, checked against the     *)
(* `affine_prefix` specification on every input of length <= MaxLen over   *)
(* Vals.                                                                   *)
(*                                                                         *)
(*   def ap_anchor(xs, ys):                                                 *)
(*       end = -1                                                          *)
(*       x0 = y0 = dx = dy = None                                           *)
(*       for k, (x, y) in enumerate(zip(xs, ys)):                           *)
(*           if k == 0:                                                    *)
(*               x0, y0 = x, y                                             *)
(*           elif dx is None:                                              *)
(*               if x != x0:                                               *)
(*                   dx, dy = x - x0, y - y0                               *)
(*               elif y != y0:                                             *)
(*                   break                                                 *)
(*           elif dx * (y - y0) != dy * (x - x0):                          *)
(*               break                                                     *)
(*           end = k                                                       *)
(*       return end                                                        *)
(*                                                                         *)
(* The Python indices are 0-based (-1 = nothing accepted); here `end` is   *)
(* the 1-based count accepted, so 0 means nothing. `dx = dy = None`        *)
(* before an anchor is the flag `have = FALSE`.                             *)
(*                                                                         *)
(* Decoy = FALSE is ap_anchor.                                             *)
(* Decoy = TRUE  is ap_skipx_decoy: a point with the same x but a          *)
(* different y is ignored instead of ending the prefix                     *)
(* (AffinePrefix_decoy.cfg).                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Vals, MaxLen, Decoy

Point == Vals \X Vals
Inputs == UNION { [1..n -> Point] : n \in 0..MaxLen }

\* Is there an affine line y = a*x + b through the first m points?
\* Cross products vanish, and equal x forces equal y (no vertical line).
Collinear(p, m) ==
    /\ \A i, j \in 1..m : p[i][1] = p[j][1] => p[i][2] = p[j][2]
    /\ \A i, j, k \in 1..m :
        (p[j][1] - p[i][1]) * (p[k][2] - p[i][2])
            = (p[j][2] - p[i][2]) * (p[k][1] - p[i][1])

\* oracle_affine_prefix on the first m points: the last index of the longest
\* collinear prefix (0 when none). Collinearity is downward closed, so the
\* CHOOSE is unique.
OracleEnd(p, m) ==
    CHOOSE e \in 0..m : Collinear(p, e) /\ (e = m \/ ~Collinear(p, e + 1))

VARIABLES p, i, open, have, x0, y0, dx, dy, end
vars == <<p, i, open, have, x0, y0, dx, dy, end>>

Init ==
    /\ p \in Inputs
    /\ i = 1
    /\ open = TRUE
    /\ have = FALSE
    /\ x0 = 0
    /\ y0 = 0
    /\ dx = 0
    /\ dy = 0
    /\ end = 0

\* Does point i lie on the line carried so far? (i = 1 starts it.)
Fits ==
    LET q == p[i] IN
    \/ i = 1
    \/ have /\ dx * (q[2] - y0) = dy * (q[1] - x0)
    \/ ~have /\ q[1] # x0
    \/ ~have /\ q[1] = x0 /\ (Decoy \/ q[2] = y0)

\* The first later point with a different x fixes the direction.
SetAnchor == ~have /\ i > 1 /\ p[i][1] # x0

Step ==
    /\ i <= Len(p)
    /\ LET q == p[i]
           accept == open /\ Fits
       IN /\ open' = accept
          /\ end' = IF accept THEN i ELSE end
          /\ have' = (have \/ (accept /\ SetAnchor))
          /\ dx' = IF accept /\ SetAnchor THEN q[1] - x0 ELSE dx
          /\ dy' = IF accept /\ SetAnchor THEN q[2] - y0 ELSE dy
          /\ x0' = IF accept /\ i = 1 THEN q[1] ELSE x0
          /\ y0' = IF accept /\ i = 1 THEN q[2] ELSE y0
          /\ i' = i + 1
    /\ UNCHANGED p

Done == i > Len(p) /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

-----------------------------------------------------------------------------
TypeOK ==
    /\ p \in Inputs
    /\ i \in 1..(MaxLen + 1)
    /\ open \in BOOLEAN
    /\ have \in BOOLEAN
    /\ x0 \in Vals
    /\ y0 \in Vals
    /\ dx \in {a - b : a, b \in Vals}
    /\ dy \in {a - b : a, b \in Vals}
    /\ end \in 0..MaxLen

\* After i - 1 points the accepted count is the longest collinear prefix.
Correct == end = OracleEnd(p, i - 1)

FinalCorrect == i > Len(p) => end = OracleEnd(p, Len(p))

Terminates == <>(i > Len(p))
=============================================================================
