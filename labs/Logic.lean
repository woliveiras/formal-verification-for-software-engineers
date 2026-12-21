abbrev Allowed (a x : Nat) : Prop := 0 < x ∧ x ≤ a

theorem witness : ∃ x : Nat, Allowed 3 x := by
  exact ⟨2, by decide⟩

theorem fits_one (a : Nat) : Allowed a 1 ↔ 1 ≤ a := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨by decide, h⟩

example : ∀ a : Nat, ¬ Allowed a 0 := by
  intro a h
  exact (Nat.lt_irrefl 0) h.1

example : (2 = 3) ∨ (2 ≠ 3) := by
  exact Or.inr (by decide)
