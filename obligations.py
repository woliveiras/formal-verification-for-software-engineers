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
    "Review.lean": NOOP | {
        "exact_result": TRANSFER["exact_result"],
        "rejected_unchanged": TRANSFER["rejected_unchanged"],
        "can_transfer_entire_balance": "∀ a b : Nat, 0 < a → applyTransfer a b a = (0, b + a)",
    },
    "Strict.lean": {
        "rejected": "∀ a x : Nat, ¬ (0 < x ∧ x ≤ a) → validate a x = none",
    },
    "09.lean": NOOP | {"swap_preserves_total": f"({CONSERVES}) swap"},
    "10.lean": {
        "append_event": """∀ (step : Nat → Nat → Nat) (s x : Nat) (xs : List Nat),
            replay step s (xs ++ [x]) = step (replay step s xs) x"""
    },
    "12.lean": COUNTEREXAMPLE,
    "13.lean": {
        "noop_fails": f"¬ ({CONTRACT}) noop",
        "noop_fails_at_limit": f"¬ ({CONTRACT}) noop",
    },
    "14.lean": TRANSFER | {
        "rejected_credit": f"""∀ (f : Move), ({CONTRACT}) f →
            ∀ a b x : Nat, ¬ (0 < x ∧ x ≤ a) → (f a b x).2 = b""",
        "meets_contract": f"({CONTRACT}) applyTransfer",
        "credit": "∀ a b x : Nat, (0 < x ∧ x ≤ a) → (applyTransfer a b x).2 = b + x",
        "credit_from_contract": f"""∀ (f : Move), ({CONTRACT}) f →
            ∀ a b x : Nat, (0 < x ∧ x ≤ a) → (f a b x).2 = b + x""",
        "debit_from_contract": f"""∀ (f : Move), ({CONTRACT}) f →
            ∀ a b x : Nat, (0 < x ∧ x ≤ a) → (f a b x).1 = a - x""",
    },
    "11.lean": {
        "fits_before": "10 ≤ (100 : Nat)",
        "debit_value": "∀ (a x : Nat) (h : x ≤ a), debit a x h = a - x",
    },
    "15.lean": {
        "restore": """∀ (a : Nat) (x : {n : Nat // 0 < n ∧ n ≤ a}),
            debit a x + x.val = a""",
        "accepted": "∀ a x : Nat, (0 < x ∧ x ≤ a) → (validate a x).map Subtype.val = some x",
        "rejected": "∀ a x : Nat, ¬ (0 < x ∧ x ≤ a) → validate a x = none",
    },
    "16.lean": TRANSFER | {
        "replay_empty": "∀ s : Nat × Nat, replay s [] = s",
        "replay_next": """∀ (s : Nat × Nat) (x : Nat) (xs : List Nat),
            replay s (x :: xs) = replay (applyTransfer s.1 s.2 x) xs""",
        "history_total": """∀ (s : Nat × Nat) (xs : List Nat),
            (replay s xs).1 + (replay s xs).2 = s.1 + s.2"""
    },
    "17.lean": {"serial_safe": "serial.debits ≤ 1", "race_unsafe": "¬ (raced.debits ≤ 1)"},
    "19.lean": {
        "fresh": """∀ (rows : List Entry) (e : Entry),
            rows.find? (fun row => row.key == e.key) = none →
            post rows e = (e :: rows, .created)""",
        "seen": """∀ (rows : List Entry) (e old : Entry),
            rows.find? (fun row => row.key == e.key) = some old →
            post rows e = (rows, if old.amount = e.amount then .duplicate else .conflict)""",
        "retry_same": """∀ (rows : List Entry) (e : Entry),
            (post (post rows e).1 e).1 = (post rows e).1"""
    },
    "21.lean": ORIGINAL | {"meets_contract": f"({CONTRACT}) applyTransfer"},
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
        "zero_of_no_positive": "∀ count : Nat, ¬ 0 < count → count = 0",
        "witness": "∃ x : Nat, 0 < x ∧ x ≤ 3",
        "fits_one": "∀ a : Nat, (0 < 1 ∧ 1 ≤ a) ↔ 1 ≤ a",
    },
    "Tactics.lean": {
        "restored": "∀ a x : Nat, x ≤ a → debit a x + x = a",
        "unchanged": "∀ a x : Nat, ¬ x ≤ a → debit a x = a",
        "never_more": "∀ a x : Nat, debit a x ≤ a",
    },
    "Discovery.lean": {
        "extend_limit": "∀ n m k : Nat, n ≤ m → k + n ≤ k + m",
        "remaining_limit": "∀ a x y : Nat, x ≤ a → y ≤ a - x → x + y ≤ a",
    },
    "Equivalence.lean": {
        "same_policy": """∀ f : Nat → Nat → Nat,
            (∀ a x, (0 < x ∧ x ≤ a → f a x = x) ∧ (¬ (0 < x ∧ x ≤ a) → f a x = 0)) ↔
            (∀ a x, f a x = if x ≤ a then x else 0)""",
    },
    "Stock.lean": {
        "zero_rejected": "∀ s : Stock, ¬ Fits s 0",
        "two_conserve": """∀ (s : Stock) (qs : List Nat),
            (firstTwo s qs).free + (firstTwo s qs).held = s.free + s.held""",
        "still_conserves": """∀ (s : Stock) (qs : List Nat),
            (firstOnly s qs).free + (firstOnly s qs).held = s.free + s.held""",
        "release_rule": """∀ (s : Stock) (q : Nat),
            ((0 < q ∧ q ≤ s.held) → release s q = ⟨s.free + q, s.held - q⟩) ∧
            (¬ (0 < q ∧ q ≤ s.held) → release s q = s)""",
        "undo": """∀ (s : Stock) (q : Nat),
            (0 < q ∧ q ≤ s.free) → release (reserve s q) q = s""",
        "process_empty": "∀ s : Stock, process s [] = s",
        "process_next": """∀ (s : Stock) (q : Nat) (qs : List Nat),
            process s (q :: qs) = process (reserve s q) qs""",
        "correct": """∀ (s : Stock) (q : Nat),
            ((0 < q ∧ q ≤ s.free) → reserve s q = ⟨s.free - q, s.held + q⟩) ∧
            (¬ (0 < q ∧ q ≤ s.free) → reserve s q = s)""",
        "conserve": """∀ (s : Stock) (q : Nat),
            (reserve s q).free + (reserve s q).held = s.free + s.held""",
        "capacity": """∀ (s : Stock) (qs : List Nat),
            (process s qs).free + (process s qs).held = s.free + s.held""",
    },
    "StockReview.lean": {
        "parallel_rule": "∀ a x y : Nat, parallelHolds a x y = approve a x + approve a y",
        "still_bounded": "∀ a x y : Nat, skipSecond a x y ≤ a",
        "approval_rule": "∀ a x : Nat, approve a x = (if x ≤ a then x else 0)",
        "serial_rule": """∀ a x y : Nat,
            serialHolds a x y = approve a x + approve (a - approve a x) y""",
        "one_fits": "∀ a x : Nat, approve a x ≤ a",
        "oversold": "parallelHolds 3 2 2 > 3",
        "serial_bound": "∀ a x y : Nat, serialHolds a x y ≤ a",
    },
    "Audit.lean": ORIGINAL,
}


WITNESSES = {
    "Strict.lean": [
        "validate 100 100 = none",
        "(validate 100 10).map Subtype.val = some 10",
    ],
    "11.lean": ["debit 100 100 (by decide) = 0"],
    "14.lean": ["applyTransfer 100 7 10 = (90, 17)"],
    "15.lean": [
        "(validate 100 100).map (debit 100) = some 0",
        "validate 100 0 = none",
        "validate 3 10 = none",
    ],
    "16.lean": [
        "replay (10, 0) [10] = (0, 10)",
        "replay (100, 0) [0, 10] = (90, 10)",
    ],
    "19.lean": [
        "post [] ⟨1, 10⟩ = ([⟨1, 10⟩], .created)",
        "post [⟨1, 10⟩] ⟨2, 10⟩ = ([⟨2, 10⟩, ⟨1, 10⟩], .created)",
        "post [⟨1, 10⟩] ⟨1, 10⟩ = ([⟨1, 10⟩], .duplicate)",
        "post [⟨1, 10⟩] ⟨1, 20⟩ = ([⟨1, 10⟩], .conflict)",
    ],
    "Stock.lean": [
        "¬ Fits ⟨3, 2⟩ 0",
        "firstOnly ⟨3, 2⟩ [2, 2] = ⟨1, 4⟩",
        "firstOnly ⟨3, 2⟩ [4, 1] = ⟨3, 2⟩",
        "firstTwo ⟨3, 2⟩ [2, 3] = ⟨1, 4⟩",
        "firstTwo ⟨3, 2⟩ [4, 1, 1] = ⟨2, 3⟩",
        "process ⟨3, 2⟩ [1, 1, 1] = ⟨0, 5⟩",
        "firstTwo ⟨3, 2⟩ [1, 1, 1] = ⟨1, 4⟩",
        "process ⟨3, 2⟩ [2, 1] = ⟨0, 5⟩",
        "process ⟨3, 2⟩ [4, 1] = ⟨2, 3⟩",
        "firstOnly ⟨3, 2⟩ [2, 1] ≠ process ⟨3, 2⟩ [2, 1]",
    ],
    "StockReview.lean": [
        "parallelHolds 3 2 1 = 3",
        "parallelHolds 3 4 1 = 1",
        "serialHolds 3 2 1 = 3",
        "serialHolds 3 4 1 = 1",
        "skipSecond 3 2 1 ≠ serialHolds 3 2 1",
        "skipSecond 3 2 2 = 2",
        "skipSecond 3 2 1 = 2",
        "skipSecond 3 4 1 = 0",
    ],
}


# Alternate proof shapes still have to establish the original conclusions.
PRACTICE_BRIDGES = """theorem fromGuard (f : Nat → Nat → Nat)
    (spec : ∀ a x, f a x = if 0 < x ∧ x ≤ a then x else 0) : ByEquation f := by
  apply (same_policy f).mp
  intro a x
  rw [spec a x]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem over (n : Nat) (count : n = 4) : n > 3 := by
  rw [count]
  decide
"""

PRACTICE_PROOFS = {
    # Correctness and undo may use the reader's equivalent admission predicate.
    "correct": """by
  first
  | exact correct
  | intro s q
    rw [← auditAdmission s q]
    exact correct s q""",
    "undo": """by
  first
  | exact undo
  | intro s q
    rw [← auditAdmission s q]
    exact undo s q""",
    "approval_rule": """by
  first
  | exact approval_rule
  | exact (PolicyCheck.same_policy approve).mp approval_rule
  | exact PolicyCheck.fromGuard approve approval_rule""",
    "oversold": """by
  first
  | exact oversold
  | exact Nat.not_le.mp oversold
  | exact PolicyCheck.over _ oversold""",
}


def audit_source(name, *, requirements=None, witnesses=None, practice=False):
    """Append checks in memory so the chapters remain standalone files."""
    names = THEOREMS.get(name, {}) if requirements is None else requirements
    claims = WITNESSES.get(name, []) if witnesses is None else witnesses
    prefix = "open Transfer\n" if name in ("Audit.lean", "21.lean") else ""
    checks = [prefix]
    if name in ("Stock.lean", "Release.lean"):
        # Check admission itself, even if reserve and its proof use a different guard.
        checks.append("""theorem auditAdmission (s : Stock) (q : Nat) :
    Fits s q ↔ 0 < q ∧ q ≤ s.1 := by
  first
  | exact Iff.rfl
  | exact fits_rule s q
  | fail "Check Fits against the admission policy. For an equivalent definition, prove fits_rule (s : Stock) (q : Nat) : Fits s q ↔ 0 < q ∧ q ≤ s.1"
#print axioms auditAdmission
""")
    for theorem, statement in names.items():
        proof = PRACTICE_PROOFS.get(theorem, theorem) if practice else theorem
        checks.append(f"example : ({statement}) := {proof}\n#print axioms {theorem}\n")
    for claim in claims:
        # A student may decide the guard directly without a Decidable instance for Fits.
        proof = "zero_rejected _" if practice and claim == "¬ Fits ⟨3, 2⟩ 0" else "by decide"
        checks.append(f"example : {claim} := {proof}\n")
    return "".join(checks)
