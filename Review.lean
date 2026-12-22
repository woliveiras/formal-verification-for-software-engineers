-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

theorem noop_preserves_total (a b amount : Nat) :
    (noop a b amount).1 + (noop a b amount).2 = a + b := by
  rfl

abbrev Valid (balance amount : Nat) : Prop := 0 < amount ∧ amount ≤ balance

def applyTransfer (a b amount : Nat) : Balances :=
  if Valid a amount then (a - amount, b + amount) else (a, b)

theorem exact_result (a b amount : Nat) (h : Valid a amount) :
    applyTransfer a b amount = (a - amount, b + amount) := by
  exact ite_eq_left h

theorem rejected_unchanged (a b amount : Nat) (h : ¬ Valid a amount) :
    applyTransfer a b amount = (a, b) := by
  exact ite_eq_right h

example : applyTransfer 100 0 100 = (0, 100) := by decide

theorem can_transfer_entire_balance (a b : Nat) (h : 0 < a) :
    applyTransfer a b a = (0, b + a) := by
  have fits : Valid a a := ⟨h, Nat.le_refl a⟩
  rw [exact_result a b a fits, Nat.sub_self]
