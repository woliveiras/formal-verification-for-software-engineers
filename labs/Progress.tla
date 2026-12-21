---- MODULE Progress ----
VARIABLE paid
Init == paid = FALSE
Pay == /\ ~paid /\ paid' = TRUE
Base == Init /\ [][Pay]_paid
Fair == Base /\ WF_paid(Pay)
EventuallyPaid == <>paid
====
