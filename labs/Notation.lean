#check (fun a b : Nat => a != b)
#check (fun a b : Nat => a ≠ b)
#check (forall x : Nat, x <= 3 -> x <= 4)

example (h : (1 : Nat) = 2) : False := by
  have different : (1 : Nat) ≠ 2 := by decide
  exact different h
