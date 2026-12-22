abbrev Amount (a : Nat) := { x : Nat // 0 < x ∧ x ≤ a }

def validate (a x : Nat) : Option (Amount a) :=
  if h : 0 < x ∧ x ≤ a then some ⟨x, h⟩ else none

def debit (a : Nat) (x : Amount a) := a - x.val

theorem restore (a : Nat) (x : Amount a) :
    debit a x + x.val = a :=
  Nat.sub_add_cancel x.property.2

#eval (validate 100 10).map (debit 100)
#eval (validate 100 0).map (debit 100)
#eval (validate 3 10).map (debit 3)

#eval (validate 100 100).map (debit 100)

example (a b x : Nat) (h : x ≤ a) :
    (if x ≤ a then a - x else a) + (b + x) = a + b := by
  simp [h]
  trace_state
  rw [Nat.add_comm b x, ← Nat.add_assoc, Nat.sub_add_cancel h]

theorem accepted (a x : Nat) (h : 0 < x ∧ x ≤ a) :
    (validate a x).map Subtype.val = some x := by
  simp [validate, h]

theorem rejected (a x : Nat) (h : ¬ (0 < x ∧ x ≤ a)) :
    validate a x = none := by
  simp [validate, h]

#eval (validate 100 80).map (debit 100)
#eval (validate 20 80).map (debit 20)
