"""Mutation tests for the verifier. These only edit temporary copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from subprocess import run

from check import check_config, check_lean, check_practice, check_progress


class VerificationTests(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)

    def mutate(self, name, old, new):
        original = (Path("labs") / name).read_text()
        self.assertIn(old, original)
        path = self.work / name
        path.write_text(original.replace(old, new, 1))
        return path

    def test_empty_proof_file(self):
        path = self.work / "14.lean"
        path.write_text("")
        with self.assertRaisesRegex(SystemExit, "14.lean"):
            check_lean(path)

    def test_missing_theorem(self):
        path = self.mutate("14.lean", "theorem meets_contract", "theorem other")
        with self.assertRaisesRegex(SystemExit, "meets_contract"):
            check_lean(path)

    def test_weaker_contract_with_a_valid_proof(self):
        # The edited chapter still compiles on its own.
        src = Path("labs/14.lean").read_text()
        path = self.mutate("14.lean", src[src.index("theorem meets_contract"):src.index("theorem rejected_credit")],
                           "theorem meets_contract : True := by trivial\n")
        with self.assertRaisesRegex(SystemExit, "meets_contract"):
            check_lean(path)

    def test_strict_bound_only_breaks_full_balance_witness(self):
        path = self.mutate("13.lean", "0 < x ∧ x ≤ a", "0 < x ∧ x < a")
        strict = path.read_text().replace("exact h.2", "exact Nat.le_of_lt h.2", 1)
        interior, marker, _ = strict.partition("theorem noop_fails_at_limit")
        self.assertTrue(marker)
        lean = ["lake", "env", "lean", "-DwarningAsError=true", str(path)]
        path.write_text(interior + "\n#check noop_fails\n")
        run(lean, check=True)
        path.write_text(strict)
        result = run(lean, text=True, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("Valid 1 1", result.stdout)

    def test_changed_boundary(self):
        # Remove the local witness so only the independent audit catches the change.
        path = self.mutate("16.lean", "amount ≤ balance", "amount < balance")
        path.write_text(path.read_text().replace("Nat.sub_add_cancel h.2",
                                                 "Nat.sub_add_cancel (Nat.le_of_lt h.2)"))
        path.write_text(path.read_text().split("example : replay (10, 0)")[0])
        with self.assertRaisesRegex(SystemExit, "exact_result"):
            check_lean(path)

    def test_unreviewed_axiom(self):
        path = self.mutate("09.lean", "theorem noop_preserves_total", "axiom noop_preserves_total")
        path.write_text(path.read_text().replace(" := by\n  trace_state\n  rfl", "", 1))
        with self.assertRaisesRegex(SystemExit, "unexpected axioms"):
            check_lean(path)

    def test_stock_contract_cannot_change_with_implementation(self):
        path = self.mutate("Stock.lean", "q ≤ s.free", "q < s.free")
        # Adapt the arithmetic proof and remove the boundary witness.
        src = path.read_text().replace("Nat.sub_add_cancel h.2",
                                       "Nat.sub_add_cancel (Nat.le_of_lt h.2)")
        path.write_text(src.replace("example : reserve ⟨3, 2⟩ 3 = ⟨0, 5⟩ := by decide", ""))
        with self.assertRaisesRegex(SystemExit, r"Type mismatch[\s\S]*correct"):
            check_lean(path)

    def assert_rejected_by_audit(self, path, theorem):
        # The candidate must pass Lean on its own, including its weaker proofs.
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, rf"Type mismatch[\s\S]*{theorem}") as error:
            check_lean(path)
        self.assertIn("decide", str(error.exception))

    def test_validator_rejects_full_balance(self):
        path = self.mutate("15.lean", "if h : 0 < x ∧ x ≤ a then some ⟨x, h⟩",
                           "if h : 0 < x ∧ x < a then some ⟨x, h.1, Nat.le_of_lt h.2⟩")
        # Even if the local specifications change in lockstep, the audit must fail.
        before, marker, proofs = path.read_text().partition("theorem accepted")
        self.assertTrue(marker)
        path.write_text(before + marker + proofs.replace("x ≤ a", "x < a"))
        self.assert_rejected_by_audit(path, "accepted")

    def test_validator_rejection_cannot_be_vacuous(self):
        path = self.mutate("15.lean", "theorem rejected", "theorem original_rejected")
        with path.open("a") as lab:
            lab.write("\ntheorem rejected : True := by trivial\n")
        with self.assertRaisesRegex(SystemExit, r"Type mismatch[\s\S]*rejected"):
            check_lean(path)

    def test_fresh_key_reported_as_duplicate(self):
        path = self.mutate("19.lean", "(e :: rows, .created)", "(e :: rows, .duplicate)")
        # Match the local theorem to the defect. The ledger proof still succeeds.
        src = path.read_text().replace("(e :: rows, .created)", "(e :: rows, .duplicate)")
        path.write_text(src)
        self.assert_rejected_by_audit(path, "fresh")

    def test_seen_requires_correct_reply(self):
        # The candidate keeps the ledger unchanged but drops the reply requirement.
        path = self.mutate("19.lean",
                           "post rows e = (rows, if old.amount = e.amount then .duplicate else .conflict)",
                           "(post rows e).1 = rows")
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, r"Type mismatch[\s\S]*seen"):
            check_lean(path)

    def test_replay_discards_full_balance(self):
        path = self.work / "16.lean"
        src = Path("labs/16.lean").read_text().split("example : replay (10, 0)")[0]
        # Weaken the local step as well as replay and its conservation proof.
        path.write_text(src.replace("s.1 s.2 x)", "s.1 s.2 (if x = s.1 then 0 else x))"))
        self.assert_rejected_by_audit(path, "replay_next")

    def test_missing_empty_equation(self):
        path = self.mutate("16.lean", "theorem replay_empty", "theorem other")
        with self.assertRaisesRegex(SystemExit, "replay_empty"):
            check_lean(path)

    def test_missing_stock_admission(self):
        path = self.mutate("Stock.lean", "0 < q ∧ q ≤ s.free", "0 ≤ q ∧ q ≤ s.free")
        src = path.read_text()
        src = src[:src.index("theorem zero_rejected")] + src[src.index("example : reserve"):]
        # Preserve the original positive-quantity requirement for undo.
        src = src.replace("(q : Nat) (h : Fits s q)", "(q : Nat) (h : 0 < q ∧ q ≤ s.free)")
        path.write_text(src.replace("\n  rw [(correct s q).1 h]",
                                    "\n  rw [(correct s q).1 ⟨Nat.zero_le q, h.2⟩]"))
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, "¬Fits|¬ Fits"):
            check_lean(path)

    def test_history_drops_tail(self):
        path = self.mutate("Stock.lean", "q :: qs => process (reserve s q) qs",
                           "q :: _ => reserve s q")
        src = path.read_text().replace("(ih (reserve s q)).trans (conserve s q)",
                                        "conserve s q")
        # Keep the original [2, 2] example, but weaken the step equation.
        path.write_text(src[:src.index("example : firstOnly ⟨3, 2⟩ [2, 1]")] + """
theorem process_empty (s : Stock) : process s [] = s := by rfl
theorem process_next (s : Stock) (q : Nat) (qs : List Nat) :
    process s (q :: qs) = reserve s q := by rfl

""" + src[src.index("def firstTwo"):src.index("example : firstTwo")] +
                        src[src.index("def release"):])
        self.assert_rejected_by_audit(path, "process_next")

    def test_serial_drops_second(self):
        path = self.mutate("StockReview.lean", "serialHolds (available x y",
                           "serialHolds (available x _y")
        src = path.read_text().replace("first + approve (available - first) y", "first")
        src = src[:src.index("  have bound")] + "  exact one_fits a x\n\n" + src[src.index("#eval"):]
        path.write_text(src[:src.index("example : skipSecond 3 2 1")] + """
theorem approval_rule (a x : Nat) :
    approve a x = if x ≤ a then x else 0 := by rfl
theorem serial_rule (a x y : Nat) :
    serialHolds a x y = approve a x := by rfl
""")
        self.assert_rejected_by_audit(path, "serial_rule")

    def test_repeated_parallel_input(self):
        path = self.mutate("StockReview.lean", "parallelHolds (available x y",
                           "parallelHolds (available x _y")
        src = path.read_text().replace("approve available y", "approve available x")
        # A weaker local check still reports overselling on equal orders.
        path.write_text(src[:src.index("theorem parallel_rule")] + """
theorem parallel_rule : parallelHolds 3 2 2 = 4 := by decide

""" + src[src.index("def skipSecond"):])
        self.assert_rejected_by_audit(path, "parallel_rule")

    def test_full_balance_debit(self):
        path = self.mutate("11.lean", ":= a - x", ":= if a = x then a else a - x")
        path.write_text(path.read_text().split("example : debit 100 100")[0])
        with self.assertRaisesRegex(SystemExit, "decide"):
            check_lean(path)

    def test_equivalence_requires_both_directions(self):
        path = self.work / "Equivalence.lean"
        path.write_text("theorem same_policy : True := by trivial")
        with self.assertRaisesRegex(SystemExit, "Type mismatch"):
            check_lean(path)

    def test_practice_accepts_cases_and_checks_separate_release(self):
        stock = Path("labs/Stock.lean").read_text()
        (self.work / "Stock.lean").write_text(stock[:stock.index("def release")])
        release = self.work / "Release.lean"
        release.write_text(stock[:stock.index("def firstOnly")] + stock[stock.index("def release"):])
        review = Path("labs/StockReview.lean").read_text()
        alternate = """
theorem approval_rule (a x : Nat) :
    (0 < x ∧ x ≤ a → approve a x = x) ∧ (¬ (0 < x ∧ x ≤ a) → approve a x = 0) := by
  constructor
  · intro h
    exact ite_eq_left h.2
  · intro h
    by_cases fit : x ≤ a
    · rw [approve, ite_eq_left fit]
      cases x with
      | zero => rfl
      | succ n => exact (h ⟨Nat.zero_lt_succ n, fit⟩).elim
    · exact ite_eq_right fit

"""
        (self.work / "StockReview.lean").write_text(
            review[:review.index("theorem approval_rule")] + alternate +
            review[review.index("theorem serial_rule"):])
        check_practice(self.work)
        release.write_text(release.read_text().replace("theorem undo", "theorem removed"))
        with self.assertRaisesRegex(SystemExit, "undo"):
            check_practice(self.work)

    def test_practice_checks_student_contract(self):
        (self.work / "Stock.lean").write_text(Path("labs/Stock.lean").read_text())
        review = Path("labs/StockReview.lean").read_text()
        (self.work / "StockReview.lean").write_text(
            review[:review.index("theorem approval_rule")] +
            "theorem approval_rule : True := by trivial\n" + review[review.index("theorem serial_rule"):])
        with self.assertRaisesRegex(SystemExit, "approval_rule"):
            check_practice(self.work)

    def test_missing_approval_rule(self):
        path = self.mutate("StockReview.lean", "theorem approval_rule", "theorem other")
        with self.assertRaisesRegex(SystemExit, "approval_rule"):
            check_lean(path)

    def test_missing_serial_bound(self):
        path = self.mutate("StockReview.lean", "theorem serial_bound", "theorem other")
        with self.assertRaisesRegex(SystemExit, "serial_bound"):
            check_lean(path)

    def test_fairness_cannot_assume_payment(self):
        path = self.mutate("Progress.tla", "WF_paid(Pay)", "<>paid")
        with self.assertRaisesRegex(SystemExit, "WF_paid"):
            check_progress(path)

    def test_model_obligations(self):
        for name, old, new in [
            ("Atomic.cfg", "INVARIANT Safe", ""),
            ("Atomic.cfg", "INVARIANT Completed", ""),
            ("Stale.cfg", "INVARIANT Safe", ""),
            ("Fair.cfg", "PROPERTY EventuallyPaid", ""),
            ("Stall.cfg", "PROPERTY EventuallyPaid", ""),
            ("Atomic.cfg", "TRUE", "FALSE"),
            ("Fair.cfg", "SPECIFICATION Fair", "SPECIFICATION Base"),
        ]:
            with self.subTest(name=name, old=old):
                path = self.mutate(name, old, new)
                with self.assertRaisesRegex(SystemExit, name):
                    check_config(path)


if __name__ == "__main__":
    unittest.main()
