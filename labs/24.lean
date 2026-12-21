abbrev Move := Nat → Nat → Nat → Nat × Nat

def Weak (f : Move) : Prop :=
  ∀ a b x, (f a b x).1 + (f a b x).2 = a + b

abbrev Valid (a x : Nat) : Prop := 0 < x ∧ x ≤ a

def Contract (f : Move) : Prop :=
  ∀ a b x : Nat,
    (Valid a x → f a b x = (a - x, b + x)) ∧
    (¬ Valid a x → f a b x = (a, b))

def patch (a b _x : Nat) := (a, b)

theorem green : Weak patch := by
  intro a b x
  rfl

theorem reject : ¬ Contract patch := by
  intro ok
  have wrong := (ok 100 0 10).1 (by decide)
  exact (by decide : (100, 0) ≠ ((100 : Nat) - 10, 0 + 10)) wrong

theorem gap : ¬ (∀ f, Weak f → Contract f) := by
  intro lift
  exact reject (lift patch green)

#print axioms green
#print axioms gap
