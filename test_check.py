"""Mutation tests for the verifier. These only edit temporary copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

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
        path = self.mutate("14.lean", src[src.index("theorem meets_contract"):],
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
