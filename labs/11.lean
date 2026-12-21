def debit (a x : Nat) (_fits : x ≤ a) : Nat := a - x

#check debit
#check debit 100
#check debit 100 10
#eval debit 100 10 (by decide)
#eval debit 100 0 (by decide)
#eval decide (101 ≤ (100 : Nat))
