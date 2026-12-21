-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

abbrev Move := Nat → Nat → Nat → Nat × Nat
abbrev Valid (a x : Nat) : Prop := 0 < x ∧ x ≤ a

def Contract (f : Move) : Prop :=
  ∀ a b x : Nat,
    (Valid a x → f a b x = (a - x, b + x)) ∧
    (¬ Valid a x → f a b x = (a, b))

def applyTransfer (a b amount : Nat) : Balances :=
  if Valid a amount then (a - amount, b + amount) else (a, b)

theorem exact_result (a b amount : Nat) (h : Valid a amount) :
    applyTransfer a b amount = (a - amount, b + amount) := by
  exact ite_eq_left h

theorem rejected_unchanged (a b amount : Nat) (h : ¬ Valid a amount) :
    applyTransfer a b amount = (a, b) := by
  exact ite_eq_right h

theorem preserves_total (a b amount : Nat) :
    (applyTransfer a b amount).1 + (applyTransfer a b amount).2 = a + b := by
  by_cases h : Valid a amount
  · rw [exact_result a b amount h]
    change a - amount + (b + amount) = a + b
    rw [Nat.add_comm b amount, ← Nat.add_assoc, Nat.sub_add_cancel h.2]
  · rw [rejected_unchanged a b amount h]

example : applyTransfer 100 0 10 = (90, 10) := by decide
example : applyTransfer 100 0 101 = (100, 0) := by decide
example : applyTransfer 100 0 100 = (0, 100) := by decide
example : ¬ Valid 100 0 := by decide
example : applyTransfer 100 0 0 = (100, 0) := by decide

theorem meets_contract : Contract applyTransfer := by
  intro a b x
  exact ⟨exact_result a b x, rejected_unchanged a b x⟩
