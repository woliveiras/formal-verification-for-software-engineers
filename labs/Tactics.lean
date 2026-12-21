def debit (a x : Nat) := if x ≤ a then a - x else a

theorem restored (a x : Nat) (h : x ≤ a) : debit a x + x = a := by
  rw [debit, ite_eq_left h]
  apply Nat.sub_add_cancel
  exact h

theorem unchanged (a x : Nat) (h : ¬ x ≤ a) : debit a x = a := by
  simp [debit, h]

theorem never_more (a x : Nat) : debit a x ≤ a := by
  by_cases h : x ≤ a
  · rw [debit, ite_eq_left h]
    exact Nat.sub_le a x
  · rw [unchanged a x h]
    exact Nat.le_refl a

example : debit 3 5 = 3 := by decide
