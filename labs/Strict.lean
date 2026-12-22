abbrev Amount (a : Nat) := { x : Nat // 0 < x ∧ x ≤ a }

def validate (a x : Nat) : Option (Amount a) :=
  if h : 0 < x ∧ x < a then some ⟨x, h.1, Nat.le_of_lt h.2⟩ else none

example : (validate 100 100).map Subtype.val ≠ some 100 := by decide

theorem rejected (a x : Nat) (h : ¬ (0 < x ∧ x ≤ a)) :
    validate a x = none := by
  have strictFails : ¬ (0 < x ∧ x < a) := by
    intro strict
    exact h ⟨strict.1, Nat.le_of_lt strict.2⟩
  simp [validate, strictFails]

#print axioms rejected
