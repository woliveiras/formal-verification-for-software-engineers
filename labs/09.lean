-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

theorem noop_preserves_total (a b amount : Nat) :
    (noop a b amount).1 + (noop a b amount).2 = a + b := by
  rfl
