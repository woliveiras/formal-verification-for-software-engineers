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

example (a b x : Nat) :
    (applyTransfer a b x).1 = (if Valid a x then a - x else a) := by
  by_cases h : Valid a x
  · rw [exact_result a b x h]
    change a - x = (if Valid a x then a - x else a)
    rw [ite_eq_left h]
  · rw [rejected_unchanged a b x h, ite_eq_right h]

theorem preserves_total (a b amount : Nat) :
    (applyTransfer a b amount).1 + (applyTransfer a b amount).2 = a + b := by
  by_cases h : Valid a amount
  · rw [exact_result a b amount h]
    change a - amount + (b + amount) = a + b
    trace_state
    rw [Nat.add_comm b amount]
    rw [← Nat.add_assoc]
    rw [Nat.sub_add_cancel h.2]
  · rw [rejected_unchanged a b amount h]

example : applyTransfer 100 0 10 = (90, 10) := by decide
example : applyTransfer 100 0 101 = (100, 0) := by decide
example : applyTransfer 100 0 100 = (0, 100) := by decide
example : ¬ Valid 100 0 := by decide
example : applyTransfer 100 0 0 = (100, 0) := by decide

theorem credit (a b x : Nat) (h : Valid a x) :
    (applyTransfer a b x).2 = b + x := by
  rw [exact_result a b x h]

theorem credit_from_contract (f : Move) (spec : Contract f)
    (a b x : Nat) (h : Valid a x) :
    (f a b x).2 = b + x := by
  trace_state
  rw [(spec a b x).1 h]

theorem debit_from_contract (f : Move) (spec : Contract f)
    (a b x : Nat) (h : Valid a x) :
    (f a b x).1 = a - x := by
  rw [(spec a b x).1 h]

theorem meets_contract : Contract applyTransfer := by
  intro a b x
  exact ⟨exact_result a b x, rejected_unchanged a b x⟩

theorem rejected_credit (f : Move) (spec : Contract f)
    (a b x : Nat) (h : ¬ Valid a x) :
    (f a b x).2 = b := by
  rw [(spec a b x).2 h]

example : applyTransfer 100 7 10 = (90, 17) := by decide
