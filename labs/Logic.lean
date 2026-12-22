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

example (a : Nat) : Allowed a 1 → 1 ≤ a := (fits_one a).mp
example (a : Nat) : 1 ≤ a → Allowed a 1 := (fits_one a).mpr

example (a x : Nat) : 0 < x → x ≤ a → Allowed a x :=
  fun positive bound => ⟨positive, bound⟩

theorem zero_of_no_positive (count : Nat) (h : ¬ 0 < count) : count = 0 := by
  cases count with
  | zero => rfl
  | succ n =>
    have impossible : False := h (Nat.zero_lt_succ n)
    exact False.elim impossible
