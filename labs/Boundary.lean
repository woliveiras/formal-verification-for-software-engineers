abbrev Move := Nat → Nat → Nat → Nat × Nat
abbrev Admitted (a x : Nat) := 0 < x ∧ x < a

def proposed (a b x : Nat) :=
  if Admitted a x then (a - x, b + x) else (a, b)

theorem proposed_contract (a b x : Nat) :
    (Admitted a x → proposed a b x = (a - x, b + x)) ∧
    (¬ Admitted a x → proposed a b x = (a, b)) := by
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem unchanged_total (a b x : Nat) :
    (proposed a b x).1 + (proposed a b x).2 = a + b := by
  by_cases h : Admitted a x
  · rw [(proposed_contract a b x).1 h]
    change a - x + (b + x) = a + b
    rw [Nat.add_comm b x, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt h.2)]
  · rw [(proposed_contract a b x).2 h]

example : proposed 100 0 10 = (90, 10) := by decide
example : proposed 100 0 101 = (100, 0) := by decide

def Required (f : Move) : Prop :=
  ∀ a b x : Nat, 0 < x → x ≤ a → f a b x = (a - x, b + x)

theorem boundary_failure : ¬ Required proposed := by
  intro h
  have payment := h 100 0 100 (by decide) (by decide)
  exact (by decide : proposed 100 0 100 ≠ (0, 100)) payment
