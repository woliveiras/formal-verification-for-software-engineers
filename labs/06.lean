abbrev Balances := Nat × Nat

def noop (a b _amount : Nat) : Balances := (a, b)

#eval noop 1 0 1
#eval noop 100 0 10
#eval noop 100 7 10
#check noop
#check noop 100 0
