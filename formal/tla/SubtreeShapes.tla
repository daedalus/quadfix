---------------------------- MODULE SubtreeShapes -----------------------------
(***************************************************************************)
(* shapes_intern from library.toml as a state machine, checked against the *)
(* `subtree_shapes` specification on every parent array of length <=      *)
(* MaxLen (parents[i] < i) with labels from Labels.                        *)
(*                                                                         *)
(*   for i in range(n - 1, -1, -1):        # children before parents       *)
(*       key = (labels[i], tuple(shape[c] for c in children[i]))           *)
(*       shape[i] = ids.setdefault(key, len(ids))                          *)
(*   first = {}                                                            *)
(*   return [first.setdefault(shape[i], i) for i in range(n)]              *)
(*                                                                         *)
(* One step per node. Unordered = TRUE is shapes_unordered_decoy: the key  *)
(* holds the child ids as a multiset (sorted), so mirrored children        *)
(* collide; that needs 7 nodes (SubtreeShapes_decoy.cfg). Node v here is   *)
(* Python node v - 1; parent 0 means root.                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Labels, MaxLen, Unordered

Trees(n) == { p \in [1..n -> 0..n] : (n = 0 \/ p[1] = 0) /\ \A v \in 2..n : p[v] \in 1..(v - 1) }
Inputs == UNION { Trees(n) \X [1..n -> Labels] : n \in 0..MaxLen }

\* children in index order
Children(p, v) ==
    LET cs == { c \in DOMAIN p : p[c] = v }
    IN [m \in 1..Cardinality(cs) |->
            CHOOSE c \in cs : Cardinality({ d \in cs : d < c }) = m - 1]

\* oracle_subtree_shapes: shape = (label, child shapes in order); per node,
\* the smallest node with an equal shape.
RECURSIVE Shape(_, _, _)
Shape(p, lab, v) ==
    LET cs == Children(p, v) IN <<lab[v], [m \in DOMAIN cs |-> Shape(p, lab, cs[m])]>>
Oracle(p, lab, v) ==
    CHOOSE u \in DOMAIN p :
        Shape(p, lab, u) = Shape(p, lab, v) /\ \A w \in 1..(u - 1) : Shape(p, lab, w) # Shape(p, lab, v)

VARIABLES p, lab, i, shape, ids
vars == <<p, lab, i, shape, ids>>

\* the decoy's key: child ids as a multiset (count per id)
Key(v) ==
    LET cs == Children(p, v)
        kids == [m \in DOMAIN cs |-> shape[cs[m]]]
    IN IF Unordered
       THEN <<lab[v], [s \in 0..MaxLen |-> Cardinality({ m \in DOMAIN kids : kids[m] = s })]>>
       ELSE <<lab[v], kids>>

Init ==
    /\ \E t \in Inputs : p = t[1] /\ lab = t[2]
    /\ i = Len(p)
    /\ shape = [v \in DOMAIN p |-> -1]
    /\ ids = << >>                          \* ids[s + 1] is the key of id s

\* shape[i] = ids.setdefault(key, len(ids))
Step ==
    /\ i >= 1
    /\ LET key == Key(i)
           s == IF \E m \in DOMAIN ids : ids[m] = key
                THEN (CHOOSE m \in DOMAIN ids : ids[m] = key) - 1
                ELSE Len(ids)
       IN /\ shape' = [shape EXCEPT ![i] = s]
          /\ ids' = IF s = Len(ids) THEN Append(ids, key) ELSE ids
    /\ i' = i - 1
    /\ UNCHANGED <<p, lab>>

Done == i = 0 /\ UNCHANGED vars

Next == Step \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Step)

\* first.setdefault(shape[v], v): the smallest node with the same id.
Result == [v \in DOMAIN p |-> CHOOSE u \in DOMAIN p :
                                  shape[u] = shape[v] /\ \A w \in 1..(u - 1) : shape[w] # shape[v]]

-----------------------------------------------------------------------------
TypeOK ==
    /\ i \in 0..MaxLen
    /\ shape \in [DOMAIN p -> -1..MaxLen]

\* Nodes after i are interned: equal ids exactly when equal shapes.
InternCorrect ==
    \A u, v \in (i + 1)..Len(p) :
        (shape[u] = shape[v]) <=> (Shape(p, lab, u) = Shape(p, lab, v))

\* ids grow by one per new shape: at most one per node.
Bounded == Len(ids) <= Len(p) - i

FinalCorrect == i = 0 => \A v \in DOMAIN p : Result[v] = Oracle(p, lab, v)

Terminates == <>(i = 0)
=============================================================================
