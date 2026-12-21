def replay (step : Nat → Nat → Nat) (s : Nat) : List Nat → Nat
  | [] => s
  | x :: xs => replay step (step s x) xs

#eval replay Nat.add 7 [10, 5]

example (xs : List Nat) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change y :: (ys ++ []) = y :: ys
    trace_state
    rw [ih]

theorem append_event (step : Nat → Nat → Nat) (s x : Nat)
    (xs : List Nat) :
    replay step s (xs ++ [x]) = step (replay step s xs) x := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    trace_state
    exact ih (step s y)
