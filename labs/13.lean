abbrev Move := Nat → Nat → Nat → Nat × Nat
abbrev Valid (a x : Nat) : Prop := 0 < x ∧ x ≤ a

def noop (a b _x : Nat) := (a, b)

example (a x : Nat) : Valid a x → x ≤ a := by
  intro h
  exact h.2

def Contract (f : Move) : Prop :=
  ∀ a b x : Nat,
    (Valid a x → f a b x = (a - x, b + x)) ∧
    (¬ Valid a x → f a b x = (a, b))

theorem noop_fails : ¬ Contract noop := by
  intro h
  have wrong := (h 100 0 10).1 (by decide)
  trace_state
  exact (by decide : (100, 0) ≠ ((100 : Nat) - 10, 0 + 10)) wrong
