abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

#eval noop 100 0 10
#eval noop 100 7 10
#check noop
