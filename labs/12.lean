-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

theorem noop_counterexample : (noop 100 0 10).2 ≠ 0 + 10 := by
  decide

example : (0 < 1 ∧ 1 ≤ (1 : Nat)) ∧ (noop 1 7 1).2 ≠ 7 + 1 := by
  decide
