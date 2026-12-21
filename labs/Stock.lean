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

example : reserve ⟨3, 2⟩ 0 = ⟨3, 2⟩ := by decide
example : reserve ⟨3, 2⟩ 4 = ⟨3, 2⟩ := by decide
example : reserve ⟨3, 2⟩ 3 = ⟨0, 5⟩ := by decide
#eval process ⟨3, 2⟩ [2, 2]
