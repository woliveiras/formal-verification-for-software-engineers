def debit (a x : Nat) (_fits : x ≤ a) : Nat := a - x

#check debit
#check debit 100
#check debit 100 10
#eval debit 100 10 (by decide)
#eval debit 100 0 (by decide)
#eval decide (101 ≤ (100 : Nat))

theorem fits_before : 10 ≤ (100 : Nat) := by decide
#eval debit 100 10 fits_before

example : debit 100 100 (by decide) = 0 := by decide

theorem debit_value (a x : Nat) (h : x ≤ a) : debit a x h = a - x := by
  rfl
