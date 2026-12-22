-- Two distinct accounts. Balances and amounts are whole units.
abbrev Balances := Nat × Nat

abbrev Valid (balance amount : Nat) : Prop := 0 < amount ∧ amount ≤ balance

def applyTransfer (a b amount : Nat) : Balances :=
  if Valid a amount then (a - amount, b + amount) else (a, b)

theorem exact_result (a b amount : Nat) (h : Valid a amount) :
    applyTransfer a b amount = (a - amount, b + amount) := by
  exact ite_eq_left h

theorem rejected_unchanged (a b amount : Nat) (h : ¬ Valid a amount) :
    applyTransfer a b amount = (a, b) := by
  exact ite_eq_right h

theorem preserves_total (a b amount : Nat) :
    (applyTransfer a b amount).1 + (applyTransfer a b amount).2 = a + b := by
  by_cases h : Valid a amount
  · rw [exact_result a b amount h]
    change a - amount + (b + amount) = a + b
    rw [Nat.add_comm b amount, ← Nat.add_assoc, Nat.sub_add_cancel h.2]
  · rw [rejected_unchanged a b amount h]

def replay (s : Balances) : List Nat → Balances
  | [] => s
  | x :: xs => replay (applyTransfer s.1 s.2 x) xs

#eval replay (100, 0) [10, 101, 10]
#eval replay (100, 0) [80, 30]
#eval replay (100, 0) [30, 80]

example (u t s : Nat) (tail : u = t) (head : t = s) : u = s := by
  exact tail.trans head

theorem history_total (s : Balances) (xs : List Nat) :
    (replay s xs).1 + (replay s xs).2 = s.1 + s.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (applyTransfer s.1 s.2 x)).trans
      (preserves_total s.1 s.2 x)

theorem replay_empty (s : Balances) : replay s [] = s := by rfl

theorem replay_next (s : Balances) (x : Nat) (xs : List Nat) :
    replay s (x :: xs) = replay (applyTransfer s.1 s.2 x) xs := by rfl

example : replay (10, 0) [10] = (0, 10) := by decide
