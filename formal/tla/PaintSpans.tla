------------------------------ MODULE PaintSpans ------------------------------
(***************************************************************************)
(* paint_skiplist from library.toml as a state machine, checked against    *)
(* the `paint_spans` specification on every list of at most MaxSpans spans *)
(* (off, size) with off, size in 0..MaxOff, 0..MaxSize.                    *)
(*                                                                         *)
(*   for j, (o, s) in enumerate(spans):                                    *)
(*       i = o                                                             *)
(*       while i < o + s:                                                  *)
(*           r = find(i)               # follow nxt, then compress i..r    *)
(*           if r >= o + s: break                                          *)
(*           owner[r] = j; nxt[r] = r + 1; i = r + 1                       *)
(*                                                                         *)
(* One step per find (with its compression) and claim. FirstByte = TRUE is *)
(* paint_firstbyte_decoy: a span whose first byte is taken is skipped      *)
(* (PaintSpans_decoy.cfg). Bytes are 0-based as in Python; spans 1-based.  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS MaxSpans, MaxOff, MaxSize, FirstByte

Span == (0..MaxOff) \X (0..MaxSize)
Inputs == UNION { [1..n -> Span] : n \in 0..MaxSpans }
End(sp) == IF sp = << >> THEN 0
           ELSE CHOOSE e \in { sp[j][1] + sp[j][2] : j \in 1..Len(sp) } :
                    \A j \in 1..Len(sp) : sp[j][1] + sp[j][2] <= e
Bytes == 0..(MaxOff + MaxSize)

\* oracle_paint_spans: byte b belongs to the first span covering it, else -1.
Covers(sp, j, b) == sp[j][1] <= b /\ b < sp[j][1] + sp[j][2]
Owner(sp, b, upto) ==
    IF \E j \in 1..upto : Covers(sp, j, b)
    THEN CHOOSE j \in 1..upto : Covers(sp, j, b) /\ \A k \in 1..(j - 1) : ~Covers(sp, k, b)
    ELSE -1

\* find(i): the root of i's chain, nxt^k(i) with nxt[root] = root.
RECURSIVE Find(_, _)
Find(nx, i) == IF nx[i] = i THEN i ELSE Find(nx, nx[i])

\* The nodes on the way, which `while nxt[i] != r: nxt[i], i = r, nxt[i]`
\* repoints (all but the last, whose pointer is r already).
RECURSIVE Chain(_, _)
Chain(nx, i) == IF nx[i] = i THEN {} ELSE {i} \cup Chain(nx, nx[i])

VARIABLES sp, j, i, owner, nxt, pc
vars == <<sp, j, i, owner, nxt, pc>>

Lo == sp[j][1]
Hi == sp[j][1] + sp[j][2]

Init ==
    /\ sp \in Inputs
    /\ j = 1
    /\ i = 0
    /\ owner = [b \in 0..(End(sp) - 1) |-> -1]
    /\ nxt = [b \in 0..End(sp) |-> b]
    /\ pc = "span"

\* Start span j at its offset (the decoy refuses it if that byte is taken).
StartSpan ==
    /\ pc = "span"
    /\ IF j > Len(sp)
       THEN pc' = "done" /\ UNCHANGED i
       ELSE /\ i' = Lo
            /\ pc' = IF FirstByte /\ sp[j][2] > 0 /\ owner[Lo] # -1 THEN "next" ELSE "find"
    /\ UNCHANGED <<sp, j, owner, nxt>>

\* r = find(i), compressing every pointer on the way to r; claim r if inside.
FindClaim ==
    /\ pc = "find"
    /\ IF i >= Hi
       THEN pc' = "next" /\ UNCHANGED <<i, owner, nxt>>
       ELSE LET r == Find(nxt, i)
                path == Chain(nxt, i)
                comp == [b \in DOMAIN nxt |-> IF b \in path THEN r ELSE nxt[b]]
            IN IF r >= Hi
               THEN /\ nxt' = comp
                    /\ pc' = "next"
                    /\ UNCHANGED <<i, owner>>
               ELSE /\ owner' = [owner EXCEPT ![r] = j]
                    /\ nxt' = [comp EXCEPT ![r] = r + 1]
                    /\ i' = r + 1
                    /\ UNCHANGED pc
    /\ UNCHANGED <<sp, j>>

NextSpan ==
    /\ pc = "next"
    /\ j' = j + 1
    /\ pc' = "span"
    /\ UNCHANGED <<sp, i, owner, nxt>>

Done == pc = "done" /\ UNCHANGED vars

Next == StartSpan \/ FindClaim \/ NextSpan \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(StartSpan \/ FindClaim \/ NextSpan)

-----------------------------------------------------------------------------
TypeOK ==
    /\ sp \in Inputs
    /\ j \in 1..(MaxSpans + 1)
    /\ i \in Bytes \cup {MaxOff + MaxSize + 1}
    /\ pc \in {"span", "find", "next", "done"}

\* Pointers only move right, and everything they skip is claimed: so a
\* find never passes a free byte.
SkipSound ==
    \A b \in DOMAIN nxt :
        /\ nxt[b] >= b
        /\ \A c \in DOMAIN owner : b <= c /\ c < nxt[b] => owner[c] # -1

\* Spans 1..j-1 are fully painted: owner agrees with the oracle on them.
PrefixCorrect ==
    pc \in {"span", "done"} =>
        \A b \in DOMAIN owner : owner[b] = Owner(sp, b, j - 1)

FinalCorrect ==
    pc = "done" => \A b \in DOMAIN owner : owner[b] = Owner(sp, b, Len(sp))

Terminates == <>(pc = "done")
=============================================================================
