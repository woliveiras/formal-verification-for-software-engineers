-- Compare the two contracts for any implementation, without unfolding approve.
def ByCases (f : Nat → Nat → Nat) : Prop :=
  ∀ a x, (0 < x ∧ x ≤ a → f a x = x) ∧ (¬ (0 < x ∧ x ≤ a) → f a x = 0)

def ByEquation (f : Nat → Nat → Nat) : Prop :=
  ∀ a x, f a x = if x ≤ a then x else 0

theorem same_policy (f : Nat → Nat → Nat) : ByCases f ↔ ByEquation f := by
  constructor
  · intro spec a x
    by_cases h : x ≤ a
    · rw [ite_eq_left h]
      cases x with
      | zero => exact (spec a 0).2 (fun p => Nat.lt_irrefl 0 p.1)
      | succ n => exact (spec a _).1 ⟨Nat.zero_lt_succ n, h⟩
    · rw [ite_eq_right h]
      exact (spec a x).2 (fun p => h p.2)
  · intro spec a x
    rw [spec a x]
    constructor
    · intro h
      exact ite_eq_left h.2
    · intro h
      by_cases fit : x ≤ a
      · rw [ite_eq_left fit]
        cases x with
        | zero => rfl
        | succ n => exact (h ⟨Nat.zero_lt_succ n, fit⟩).elim
      · exact ite_eq_right fit

#print axioms same_policy
