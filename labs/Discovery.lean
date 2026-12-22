example (n m k : Nat) (h : n ≤ m) : k + n ≤ k + m := by
  exact?

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by
  apply?

#check Nat.add_le_add_iff_left
#check Nat.add_le_add_left
#check Nat.sub_add_cancel

theorem extend_limit (n m k : Nat) (h : n ≤ m) : k + n ≤ k + m := by
  exact Nat.add_le_add_left h k

example (n m k : Nat) (h : n ≤ m) : k + n ≤ k + m := by
  exact Nat.add_le_add_iff_left.mpr h

example (n m k : Nat) (h : n ≤ m) : k + n ≤ k + m := by
  exact Nat.add_le_add_left h _

theorem remaining_limit (a x y : Nat) (fits : x ≤ a) (rest : y ≤ a - x) :
    x + y ≤ a := by
  have bound := Nat.add_le_add_left rest x
  trace_state
  rw [Nat.add_comm x (a - x)] at bound
  rw [Nat.sub_add_cancel fits] at bound
  exact bound
