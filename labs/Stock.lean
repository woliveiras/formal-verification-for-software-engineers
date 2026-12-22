structure Stock where
  free : Nat
  held : Nat
  deriving Repr, DecidableEq

abbrev Fits (s : Stock) (q : Nat) := 0 < q ∧ q ≤ s.free

def Spec (f : Stock → Nat → Stock) : Prop :=
  ∀ s q,
    (Fits s q → f s q = ⟨s.free - q, s.held + q⟩) ∧
    (¬ Fits s q → f s q = s)

def reserve (s : Stock) (q : Nat) : Stock :=
  if Fits s q then ⟨s.free - q, s.held + q⟩ else s

theorem correct : Spec reserve := by
  intro s q
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

def total (s : Stock) := s.free + s.held

theorem conserve (s : Stock) (q : Nat) :
    total (reserve s q) = total s := by
  by_cases h : Fits s q
  · rw [(correct s q).1 h]
    change s.free - q + (s.held + q) = s.free + s.held
    rw [Nat.add_comm s.held q, ← Nat.add_assoc, Nat.sub_add_cancel h.2]
  · rw [(correct s q).2 h]

def process (s : Stock) : List Nat → Stock
  | [] => s
  | q :: qs => process (reserve s q) qs

theorem capacity (s : Stock) (qs : List Nat) :
    total (process s qs) = total s := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => exact (ih (reserve s q)).trans (conserve s q)

theorem zero_rejected (s : Stock) : ¬ Fits s 0 := by
  intro h
  exact (Nat.lt_irrefl 0) h.1

example : reserve ⟨3, 2⟩ 0 = ⟨3, 2⟩ := by decide
example : reserve ⟨3, 2⟩ 4 = ⟨3, 2⟩ := by decide
example : reserve ⟨3, 2⟩ 3 = ⟨0, 5⟩ := by decide
#eval process ⟨3, 2⟩ [2, 2]

def firstOnly (s : Stock) : List Nat → Stock
  | [] => s
  | q :: _ => reserve s q

theorem still_conserves (s : Stock) (qs : List Nat) :
    total (firstOnly s qs) = total s := by
  cases qs with
  | nil => rfl
  | cons q _ => exact conserve s q

example : firstOnly ⟨3, 2⟩ [2, 2] = process ⟨3, 2⟩ [2, 2] := by decide

example : firstOnly ⟨3, 2⟩ [2, 1] ≠ process ⟨3, 2⟩ [2, 1] := by decide
example : firstOnly ⟨3, 2⟩ [2, 1] ≠ firstOnly (reserve ⟨3, 2⟩ 2) [1] := by decide
example : process ⟨3, 2⟩ [2, 1] = ⟨0, 5⟩ := by decide
example : process ⟨3, 2⟩ [4, 1] = ⟨2, 3⟩ := by decide

theorem process_empty (s : Stock) : process s [] = s := by rfl

theorem process_next (s : Stock) (q : Nat) (qs : List Nat) :
    process s (q :: qs) = process (reserve s q) qs := by rfl

def firstTwo (s : Stock) (qs : List Nat) := process s (qs.take 2)

theorem two_conserve (s : Stock) (qs : List Nat) :
    total (firstTwo s qs) = total s := capacity s (qs.take 2)

example : firstTwo ⟨3, 2⟩ [1, 1, 1] = ⟨1, 4⟩ := by decide
example : process ⟨3, 2⟩ [1, 1, 1] = ⟨0, 5⟩ := by decide
example : firstTwo ⟨3, 2⟩ [1, 1, 1] ≠ firstTwo (reserve ⟨3, 2⟩ 1) [1, 1] := by decide

def release (s : Stock) (q : Nat) : Stock :=
  if 0 < q ∧ q ≤ s.held then ⟨s.free + q, s.held - q⟩ else s

theorem release_rule (s : Stock) (q : Nat) :
    ((0 < q ∧ q ≤ s.held) → release s q = ⟨s.free + q, s.held - q⟩) ∧
    (¬ (0 < q ∧ q ≤ s.held) → release s q = s) := by
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem undo (s : Stock) (q : Nat) (h : Fits s q) :
    release (reserve s q) q = s := by
  rw [(correct s q).1 h]
  rw [(release_rule _ q).1 ⟨h.1, Nat.le_add_left q s.held⟩]
  change ⟨s.free - q + q, s.held + q - q⟩ = s
  rw [Nat.sub_add_cancel h.2, Nat.add_sub_cancel]

example : release (reserve ⟨1, 2⟩ 2) 2 = ⟨3, 0⟩ := by decide
