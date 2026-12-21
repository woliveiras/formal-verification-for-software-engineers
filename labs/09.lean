-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

theorem noop_preserves_total (a b amount : Nat) :
    (noop a b amount).1 + (noop a b amount).2 = a + b := by
  trace_state
  rfl

abbrev Move := Nat → Nat → Nat → Balances
def Conserves (f : Move) : Prop :=
  ∀ a b x : Nat, (f a b x).1 + (f a b x).2 = a + b

example : Conserves noop := noop_preserves_total

def swap (a b _amount : Nat) : Balances := (b, a)

#check Nat.add_comm
theorem swap_preserves_total (a b amount : Nat) :
    (swap a b amount).1 + (swap a b amount).2 = a + b := by
  exact Nat.add_comm b a
