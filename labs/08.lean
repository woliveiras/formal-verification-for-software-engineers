abbrev Balances := Nat × Nat
abbrev Move := Nat → Nat → Nat → Balances

def Conserves (f : Move) : Prop :=
  ∀ a b x : Nat, (f a b x).1 + (f a b x).2 = a + b

def noop (a b _x : Nat) : Balances := (a, b)

#check Conserves
#check Conserves noop
#check (fun (h : Conserves noop) => h 100 0 10)
#eval decide ((noop 100 0 10).2 = 10)

#check (fun (h : Conserves noop) => h 20 7 3)
