---- MODULE Race ----
EXTENDS Naturals
CONSTANT Recheck
VARIABLES pc, debits
vars == <<pc, debits>>
Workers == {1, 2}
Init == /\ pc = [i \in Workers |-> "start"]
        /\ debits = 0

Read(i) == /\ pc[i] = "start"
           /\ pc' = [pc EXCEPT ![i] =
                IF debits = 0 THEN "ready" ELSE "done"]
           /\ UNCHANGED debits

Write(i) == /\ pc[i] = "ready"
            /\ pc' = [pc EXCEPT ![i] = "done"]
            /\ debits' = IF Recheck /\ debits > 0
                         THEN debits ELSE debits + 1

Next == \/ \E i \in Workers : Read(i) \/ Write(i)
        \/ /\ \A i \in Workers : pc[i] = "done"
           /\ UNCHANGED vars

Safe == debits <= 1
Completed == (\A i \in Workers : pc[i] = "done") => debits = 1
====
