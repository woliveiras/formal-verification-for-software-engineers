"""Mutation tests for the verifier. These only edit temporary copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from subprocess import run

from check import check_config, check_lean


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

    def test_changed_boundary(self):
        # Chapter 16 has no full-balance example to catch the altered domain.
        path = self.mutate("16.lean", "amount ≤ balance", "amount < balance")
        path.write_text(path.read_text().replace("Nat.sub_add_cancel h.2",
                                                 "Nat.sub_add_cancel (Nat.le_of_lt h.2)"))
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

""" + src[src.index("def release"):])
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

    def test_missing_approval_rule(self):
        path = self.mutate("StockReview.lean", "theorem approval_rule", "theorem other")
        with self.assertRaisesRegex(SystemExit, "approval_rule"):
            check_lean(path)

    def test_missing_serial_bound(self):
        path = self.mutate("StockReview.lean", "theorem serial_bound", "theorem other")
        with self.assertRaisesRegex(SystemExit, "serial_bound"):
            check_lean(path)

    def test_model_obligations(self):
        for name, old, new in [
            ("Atomic.cfg", "INVARIANT Safe", ""),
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
