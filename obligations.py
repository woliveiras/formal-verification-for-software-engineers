"""Independent Lean expectations for the chapter listings.

Lean elaborates these types alongside each listing. In particular, changing
Valid or Contract in a chapter must not change the requirement checked here.
"""

CONTRACT = """fun f : Nat → Nat → Nat → Nat × Nat =>
  ∀ a b x : Nat,
    ((0 < x ∧ x ≤ a) → f a b x = (a - x, b + x)) ∧
    (¬ (0 < x ∧ x ≤ a) → f a b x = (a, b))"""

CONSERVES = """fun f : Nat → Nat → Nat → Nat × Nat =>
  ∀ a b x : Nat, (f a b x).1 + (f a b x).2 = a + b"""

NOOP = {"noop_preserves_total": f"({CONSERVES}) noop"}
COUNTEREXAMPLE = {"noop_counterexample": "(noop 100 0 10).2 ≠ 0 + 10"}
TRANSFER = {
    "exact_result": """∀ a b x : Nat, (0 < x ∧ x ≤ a) →
        applyTransfer a b x = (a - x, b + x)""",
    "rejected_unchanged": """∀ a b x : Nat, ¬ (0 < x ∧ x ≤ a) →
        applyTransfer a b x = (a, b)""",
    "preserves_total": f"({CONSERVES}) applyTransfer",
}
ORIGINAL = NOOP | COUNTEREXAMPLE | TRANSFER

# The keys are required declaration names. Checks for printed values and
# concrete boundary examples complement these universal statements.
THEOREMS = {
    "09.lean": NOOP | {"swap_preserves_total": f"({CONSERVES}) swap"},
    "10.lean": {
        "append_event": """∀ (step : Nat → Nat → Nat) (s x : Nat) (xs : List Nat),
            replay step s (xs ++ [x]) = step (replay step s xs) x"""
    },
    "12.lean": COUNTEREXAMPLE,
    "13.lean": {"noop_fails": f"¬ ({CONTRACT}) noop"},
    "14.lean": TRANSFER | {
        "meets_contract": f"({CONTRACT}) applyTransfer",
        "credit": "∀ a b x : Nat, (0 < x ∧ x ≤ a) → (applyTransfer a b x).2 = b + x",
        "credit_from_contract": f"""∀ (f : Move), ({CONTRACT}) f →
            ∀ a b x : Nat, (0 < x ∧ x ≤ a) → (f a b x).2 = b + x""",
        "debit_from_contract": f"""∀ (f : Move), ({CONTRACT}) f →
            ∀ a b x : Nat, (0 < x ∧ x ≤ a) → (f a b x).1 = a - x""",
    },
    "11.lean": {"fits_before": "10 ≤ (100 : Nat)"},
    "15.lean": {
        "restore": """∀ (a : Nat) (x : {n : Nat // 0 < n ∧ n ≤ a}),
            debit a x + x.val = a"""
    },
    "16.lean": TRANSFER | {
        "history_total": """∀ (s : Nat × Nat) (xs : List Nat),
            (replay s xs).1 + (replay s xs).2 = s.1 + s.2"""
    },
    "17.lean": {"serial_safe": "serial.debits ≤ 1", "race_unsafe": "¬ (raced.debits ≤ 1)"},
    "19.lean": {
        "retry_same": """∀ (rows : List Entry) (e : Entry),
            (post (post rows e).1 e).1 = (post rows e).1"""
    },
    "21.lean": ORIGINAL,
    "24.lean": {
        "green": f"({CONSERVES}) patch",
        "reject": f"¬ ({CONTRACT}) patch",
        "gap": f"¬ (∀ f, ({CONSERVES}) f → ({CONTRACT}) f)",
    },
    "Boundary.lean": {
        "proposed_contract": """∀ a b x : Nat,
            ((0 < x ∧ x < a) → proposed a b x = (a - x, b + x)) ∧
            (¬ (0 < x ∧ x < a) → proposed a b x = (a, b))""",
        "unchanged_total": f"({CONSERVES}) proposed",
        "boundary_failure": "¬ (∀ a b x : Nat, 0 < x → x ≤ a → proposed a b x = (a - x, b + x))",
    },
    "Logic.lean": {
        "witness": "∃ x : Nat, 0 < x ∧ x ≤ 3",
        "fits_one": "∀ a : Nat, (0 < 1 ∧ 1 ≤ a) ↔ 1 ≤ a",
    },
    "Tactics.lean": {
        "restored": "∀ a x : Nat, x ≤ a → debit a x + x = a",
        "unchanged": "∀ a x : Nat, ¬ x ≤ a → debit a x = a",
        "never_more": "∀ a x : Nat, debit a x ≤ a",
    },
    "Stock.lean": {
        "correct": """∀ (s : Stock) (q : Nat),
            ((0 < q ∧ q ≤ s.free) → reserve s q = ⟨s.free - q, s.held + q⟩) ∧
            (¬ (0 < q ∧ q ≤ s.free) → reserve s q = s)""",
        "conserve": """∀ (s : Stock) (q : Nat),
            (reserve s q).free + (reserve s q).held = s.free + s.held""",
        "capacity": """∀ (s : Stock) (qs : List Nat),
            (process s qs).free + (process s qs).held = s.free + s.held""",
    },
    "StockReview.lean": {
        "one_fits": "∀ a x : Nat, approve a x ≤ a",
        "oversold": "parallelHolds 3 2 2 > 3",
        "serial_bound": "∀ a x y : Nat, serialHolds a x y ≤ a",
    },
    "Audit.lean": ORIGINAL,
}


def audit_source(name):
    """Append checks in memory so the chapters remain standalone files."""
    names = THEOREMS.get(name, {})
    prefix = "open Transfer\n" if name in ("Audit.lean", "21.lean") else ""
    return prefix + "".join(
        f"example : ({statement}) := {theorem}\n#print axioms {theorem}\n"
        for theorem, statement in names.items()
    )
