structure State where
  recorded : Bool := false
  debits : Nat := 0
  deriving Repr

def lookup (s : State) : Bool := !s.recorded

def commit (allowed : Bool) (s : State) : State :=
  if allowed then ⟨true, s.debits + 1⟩ else s

def initial : State := {}
def first := commit (lookup initial) initial
def serial := commit (lookup first) first
def raced := commit (lookup initial) first

#eval serial
#eval raced

abbrev Safe (s : State) : Prop := s.debits ≤ 1

theorem serial_safe : Safe serial := by decide
theorem race_unsafe : ¬ Safe raced := by decide
