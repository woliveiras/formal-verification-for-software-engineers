-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

theorem noop_counterexample : (noop 100 0 10).2 ≠ 0 + 10 := by
  decide
