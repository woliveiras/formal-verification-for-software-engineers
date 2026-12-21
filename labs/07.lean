abbrev Balances := Nat × Nat

def unchecked (s : Balances) (x : Nat) : Balances :=
  match s with
  | (a, b) => (a - x, b + x)

#eval (3 : Nat) - 5
#eval unchecked (3, 0) 5
#eval (unchecked (3, 0) 5).2
#eval unchecked (100, 7) 10
