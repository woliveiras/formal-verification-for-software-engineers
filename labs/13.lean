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

example (a x : Nat) (h : Valid a x) : 0 < x := by
  have positive := h.1
  trace_state
  exact positive

theorem noop_fails : ¬ Contract noop := by
  intro h
  have wrong := (h 100 0 10).1 (by decide)
  trace_state
  have different : (100, 0) ≠ ((100 : Nat) - 10, 0 + 10) := by decide
  exact different wrong

theorem noop_fails_at_limit : ¬ Contract noop := by
  intro h
  have wrong := (h 1 0 1).1 (by decide)
  exact (by decide : (1, 0) ≠ ((1 : Nat) - 1, 0 + 1)) wrong
