structure Entry where
  key : Nat
  amount : Nat
  deriving Repr, DecidableEq

inductive Reply where
  | created | duplicate | conflict
  deriving Repr, DecidableEq

def post (rows : List Entry) (e : Entry) : List Entry × Reply :=
  match rows.find? (fun row => row.key == e.key) with
  | none => (e :: rows, .created)
  | some old =>
    if old.amount = e.amount then (rows, .duplicate)
    else (rows, .conflict)

theorem retry_same (rows : List Entry) (e : Entry) :
    (post (post rows e).1 e).1 = (post rows e).1 := by
  cases h : rows.find? (fun row => row.key == e.key) with
  | none =>
    trace_state
    simp [post, h]
  | some old =>
    by_cases same : old.amount = e.amount
    · simp [post, h, same]
    · simp [post, h, same]

def saved : Entry := ⟨1, 10⟩
def ledger := (post [] saved).1
#eval (post ledger saved).2
#eval (post ledger ⟨1, 20⟩).2
#eval (post ledger ⟨2, 10⟩).1.length

example : post ledger saved = (ledger, .duplicate) := by decide
example : post ledger ⟨1, 20⟩ = (ledger, .conflict) := by decide
example : (post ledger ⟨2, 10⟩).1.length = 2 := by decide

def corrupt : List Entry := [saved, ⟨1, 20⟩]
#eval (post corrupt saved).2
#eval (post corrupt.reverse saved).2
example : (post corrupt saved).1 = corrupt := by decide
example : (post corrupt.reverse saved).1 = corrupt.reverse := by decide

#eval (post [] saved).2
#eval (post (post [] saved).1 saved).2

theorem fresh (rows : List Entry) (e : Entry)
    (h : rows.find? (fun row => row.key == e.key) = none) :
    post rows e = (e :: rows, .created) := by
  simp [post, h]

theorem seen (rows : List Entry) (e old : Entry)
    (h : rows.find? (fun row => row.key == e.key) = some old) :
    post rows e = (rows, if old.amount = e.amount then .duplicate else .conflict) := by
  by_cases same : old.amount = e.amount
  · simp [post, h, same]
  · simp [post, h, same]
