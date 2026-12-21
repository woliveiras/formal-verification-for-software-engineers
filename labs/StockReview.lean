-- Each positive quantity represents a distinct order.
def approve (available requested : Nat) : Nat :=
  if requested ≤ available then requested else 0

def parallelHolds (available x y : Nat) : Nat :=
  approve available x + approve available y

def serialHolds (available x y : Nat) : Nat :=
  let first := approve available x
  first + approve (available - first) y

theorem one_fits (a x : Nat) : approve a x ≤ a := by
  by_cases h : x ≤ a
  · rw [approve, ite_eq_left h]
    exact h
  · rw [approve, ite_eq_right h]
    exact Nat.zero_le a

theorem oversold : parallelHolds 3 2 2 > 3 := by decide

theorem serial_bound (a x y : Nat) : serialHolds a x y ≤ a := by
  have bound := Nat.add_le_add_left (one_fits (a - approve a x) y) (approve a x)
  rw [Nat.add_comm (approve a x) (a - approve a x),
      Nat.sub_add_cancel (one_fits a x)] at bound
  exact bound

#eval parallelHolds 3 2 2
#eval serialHolds 3 2 2
