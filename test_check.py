"""Mutation tests for the verifier. These only edit temporary copies."""
from contextlib import closing, redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import sqlite3
from subprocess import run
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from check import check_config, check_lean, check_practice, check_progress, check_race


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
        src = Path("labs/14.lean").read_text()
        path = self.mutate("14.lean", src[src.index("theorem meets_contract"):src.index("theorem rejected_credit")],
                           "theorem meets_contract : True := by trivial\n")
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, r"Type mismatch[\s\S]*meets_contract"):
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
        self.assert_rejected_by_audit(path, "exact_result")

    def test_unreviewed_axiom(self):
        path = self.mutate("09.lean", "theorem noop_preserves_total", "axiom noop_preserves_total")
        path.write_text(path.read_text().replace(" := by\n  trace_state\n  rfl", "", 1))
        with self.assertRaisesRegex(SystemExit, "unexpected axioms"):
            check_lean(path)

    def test_stock_contract_cannot_change_with_implementation(self):
        path = self.mutate("Stock.lean", "q ≤ s.free", "q < s.free")
        # Keep the weakened general proofs. The independent audit supplies the examples.
        src = path.read_text().replace("Nat.sub_add_cancel h.2",
                                       "Nat.sub_add_cancel (Nat.le_of_lt h.2)")
        path.write_text("\n".join(line for line in src.splitlines() if not line.startswith("example :")))
        self.assert_rejected_by_audit(path, "correct")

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
        src = path.read_text().replace("example : debit 100 100 (by decide) = 0 := by decide", "")
        path.write_text(src.replace("debit a x h = a - x", "debit a x h = if a = x then a else a - x"))
        self.assert_rejected_by_audit(path, "debit_value")

    def test_truncated_histories_count_rejections_too(self):
        src = Path("labs/Stock.lean").read_text()
        # Taking the first accepted orders looks right on all the local examples.
        for limit in (1, 2):
            with self.subTest(limit=limit):
                path = self.work / "Stock.lean"
                if limit == 1:
                    candidate = src[:src.index("def firstOnly")] + """
def firstOnly (s : Stock) (qs : List Nat) : Stock :=
  process s ((qs.filter fun q => decide (Fits s q)).take 1)
theorem still_conserves (s : Stock) (qs : List Nat) :
    total (firstOnly s qs) = total s := capacity s _
""" + src[src.index("example : firstOnly"):]
                else:
                    candidate = src.replace("(qs.take 2)", "((qs.filter fun q => decide (Fits s q)).take 2)")
                path.write_text(candidate)
                run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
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

    def test_admission_cannot_drift_from_reserve(self):
        # The operation still has the right effect. Only the exposed predicate lies.
        src = Path("labs/Stock.lean").read_text().replace("Fits", "InternalPolicy")
        for guard in ("False", "0 < q ∧ q < s.1"):
            with self.subTest(guard=guard):
                name = "(_s : Stock) (_q : Nat)" if guard == "False" else "(s : Stock) (q : Nat)"
                changed = src.replace("theorem zero_rejected", f"abbrev Fits {name} := {guard}\n"
                                      "theorem zero_rejected").replace("¬ InternalPolicy s 0", "¬ Fits s 0")
                if guard == "False":
                    changed = changed.replace("exact (Nat.lt_irrefl 0) h.1", "exact h")
                path = self.work / "Stock.lean"
                path.write_text(changed + "\nexample : ¬ Fits ⟨3, 2⟩ 3 := by decide\n")
                run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
                with self.assertRaisesRegex(SystemExit, "Check Fits against the admission policy") as error:
                    check_lean(path, practice=True)
                self.assertIn("fits_rule", str(error.exception))
                self.assertNotIn("Unknown identifier", str(error.exception))

    def test_first_two_preserves_order(self):
        path = self.work / "Stock.lean"
        src = Path("labs/Stock.lean").read_text()
        path.write_text(src.replace("(qs.take 2)", "(qs.take 2).reverse"))
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        for practice in (False, True):
            with self.subTest(practice=practice), self.assertRaisesRegex(SystemExit, "firstTwo"):
                check_lean(path, practice=practice)

    def test_practice_accepts_explicit_guard(self):
        path = self.work / "Stock.lean"
        src = Path("labs/Stock.lean").read_text().replace("abbrev Fits", "def Fits")
        path.write_text(src.replace("if Fits s q then", "if 0 < q ∧ q ≤ s.free then"))
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        check_lean(path, practice=True)

    def test_practice_accepts_proven_admission_equivalence(self):
        src = Path("labs/Stock.lean").read_text().replace("Fits", "Bound")
        src += """
abbrev Fits (s : Stock) (q : Nat) := q ≤ s.1 ∧ 0 < q
theorem fits_rule (s : Stock) (q : Nat) : Fits s q ↔ 0 < q ∧ q ≤ s.1 := And.comm
"""
        src = src.replace("theorem zero_rejected", "theorem zero_bound")
        src += "theorem zero_rejected (s : Stock) : ¬ Fits s 0 := fun h => Nat.lt_irrefl 0 h.2\n"
        path = self.work / "Stock.lean"
        path.write_text(src)
        check_lean(path, practice=True)

    def test_equivalent_admission_used_by_contract_and_undo(self):
        src = Path("labs/Stock.lean").read_text()
        src = (src.replace("0 < q ∧ q ≤ s.free", "q ≤ s.free ∧ 0 < q")
               .replace("Nat.sub_add_cancel h.2", "Nat.sub_add_cancel h.1")
               .replace("Nat.lt_irrefl 0) h.1", "Nat.lt_irrefl 0) h.2")
               .replace("⟨h.1, Nat.le_add_left", "⟨h.2, Nat.le_add_left"))
        src += "\ntheorem fits_rule (s : Stock) (q : Nat) : Fits s q ↔ 0 < q ∧ q ≤ s.1 := And.comm\n"
        pair = src[src.index("abbrev Fits"):].replace(".free", ".1").replace(".held", ".2")
        review = Path("labs/StockReview.lean").read_text()
        (self.work / "StockReview.lean").write_text(review)
        stock = self.work / "Stock.lean"
        stock.write_text(src)
        check_practice(self.work)
        # Reuse the same proof with a pair and an independent file for release.
        stock.write_text(src[:src.index("def release")] + src[src.index("theorem fits_rule"):])
        (self.work / "Release.lean").write_text("abbrev Stock := Nat × Nat\n" + pair)
        check_practice(self.work)

    def test_practice_accepts_other_proofs_of_overselling(self):
        for conclusion in ("parallelHolds 3 2 2 = 4", "¬ parallelHolds 3 2 2 ≤ 3"):
            with self.subTest(conclusion=conclusion):
                path = self.mutate("StockReview.lean", "parallelHolds 3 2 2 > 3", conclusion)
                check_lean(path, practice=True)
        path = self.mutate("StockReview.lean", "parallelHolds 3 2 2 > 3", "parallelHolds 3 2 2 > 1")
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, "oversold"):
            check_lean(path, practice=True)

    def test_practice_accepts_explicit_positive_guard(self):
        original = Path("labs/StockReview.lean").read_text()
        path = self.work / "StockReview.lean"
        path.write_text(original[:original.index("theorem approval_rule")] + """
theorem approval_rule (a x : Nat) :
    approve a x = if 0 < x ∧ x ≤ a then x else 0 := by
  by_cases h : x ≤ a
  · rw [approve, ite_eq_left h]
    cases x with
    | zero => rfl
    | succ n => rw [ite_eq_left ⟨Nat.zero_lt_succ n, h⟩]
  · have no : ¬ (0 < x ∧ x ≤ a) := fun p => h p.2
    rw [approve, ite_eq_right h, ite_eq_right no]

""" + original[original.index("theorem serial_rule"):])
        check_lean(path, practice=True)

    def test_skip_second_must_ignore_even_after_rejection(self):
        path = self.mutate("StockReview.lean", "def skipSecond (a x _y : Nat) := approve a x",
                           "def skipSecond (a x y : Nat) := if x ≤ a then approve a x else approve a y")
        path.write_text(path.read_text().replace(":= one_fits a x", """:= by
  by_cases h : x ≤ a
  · rw [skipSecond, ite_eq_left h]
    exact one_fits a x
  · rw [skipSecond, ite_eq_right h]
    exact one_fits a y"""))
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, "skipSecond 3 4 1"):
            check_lean(path, practice=True)

    def test_debit_cannot_ignore_an_interior_amount(self):
        src = Path("labs/11.lean").read_text().split("theorem debit_value")[0]
        path = self.work / "11.lean"
        path.write_text(src.replace(":= a - x", ":= if a = 30 then a else a - x") + """
theorem debit_value (a x : Nat) (h : x ≤ a) :
    debit a x h = if a = 30 then a else a - x := by rfl
example : debit 30 10 (by decide) = 30 := by decide
""")
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, r"Type mismatch[\s\S]*debit_value"):
            check_lean(path)

    def test_article_cannot_hide_a_vacuous_boundary(self):
        path = self.work / "Review.lean"
        src = Path("Review.lean").read_text().split("example : applyTransfer 100 0 100")[0]
        path.write_text(src.replace("amount ≤ balance", "amount < balance") + """
theorem can_transfer_entire_balance (a b : Nat) (h : Valid a a) :
    applyTransfer a b a = (0, b + a) := by
  rw [exact_result a b a h, Nat.sub_self]
""")
        run(["lake", "env", "lean", "-DwarningAsError=true", str(path)], check=True)
        with self.assertRaisesRegex(SystemExit, r"Type mismatch[\s\S]*can_transfer_entire_balance"):
            check_lean(path)

    def test_printed_text_is_not_an_axiom(self):
        path = self.work / "09.lean"
        path.write_text(Path("labs/09.lean").read_text() + '\n#eval "check sorryAx in your proof"\n')
        check_lean(path)

    def test_restart_recovers_saved_key(self):
        with redirect_stdout(StringIO()):
            incident = runpy.run_path("labs/23.py")["incident"]
        for committed, reply in ((False, "created"), (True, "duplicate")):
            with self.subTest(committed=committed), redirect_stdout(StringIO()):
                _, rows = incident(committed, True, reply, initial_key="C")
                self.assertEqual(rows, [("C", 10)])

    def test_writer_lock_before_lookup(self):
        for name in ("22.py", "23.py"):
            with self.subTest(lab=name):
                with redirect_stdout(StringIO()):
                    post = runpy.run_path(str(Path("labs") / name))["post"]
                db = self.work / (name + ".db")

                class FirstWriter(sqlite3.Connection):
                    def execute(conn, sql, *args):
                        # Run the competing request just before the first lookup.
                        if sql.lstrip().upper().startswith("SELECT"):
                            with self.assertRaises(sqlite3.OperationalError) as busy:
                                post(db, "A", 10)
                            self.assertEqual(busy.exception.sqlite_errorcode, sqlite3.SQLITE_BUSY)
                        return super().execute(sql, *args)

                connect = sqlite3.connect
                factories = iter((FirstWriter, sqlite3.Connection))

                def no_wait(*args, **kwargs):
                    return connect(*args, **kwargs, timeout=0, factory=next(factories))

                with patch.object(sqlite3, "connect", side_effect=no_wait) as calls:
                    self.assertEqual(post(db, "A", 10), "created")
                    self.assertEqual(calls.call_count, 2)
                self.assertEqual(post(db, "A", 10), "duplicate")
                with closing(connect(db)) as conn:
                    rows = conn.execute("SELECT key, order_id, amount FROM ledger")
                    self.assertEqual(rows.fetchall(), [("A", 42, 10)])

    def test_ledger_primary_key(self):
        for name in ("22.py", "23.py"):
            with self.subTest(lab=name):
                with redirect_stdout(StringIO()):
                    post = runpy.run_path(str(Path("labs") / name))["post"]
                db = self.work / (name + ".db")
                self.assertEqual(post(db, "A", 10), "created")
                with closing(sqlite3.connect(db)) as conn:
                    with self.assertRaises(sqlite3.IntegrityError) as duplicate:
                        conn.execute("INSERT INTO ledger VALUES ('A', 42, 20)")
                    self.assertEqual(duplicate.exception.sqlite_errorcode,
                                     sqlite3.SQLITE_CONSTRAINT_PRIMARYKEY)

    def test_retry_older_key(self):
        # The newest instruction can belong to a different key.
        for name in ("22.py", "23.py"):
            with self.subTest(lab=name):
                with redirect_stdout(StringIO()):
                    post = runpy.run_path(str(Path("labs") / name))["post"]
                db = self.work / (name + ".db")
                self.assertEqual(post(db, "A", 10), "created")
                self.assertEqual(post(db, "B", 20), "created")
                for amount, expected in ((10, "duplicate"), (20, "conflict")):
                    self.assertEqual(post(db, "A", amount), expected)
                    with closing(sqlite3.connect(db)) as conn:
                        rows = conn.execute("SELECT key, order_id, amount FROM ledger ORDER BY key")
                        self.assertEqual(rows.fetchall(), [("A", 42, 10), ("B", 42, 20)])

    def test_race_cannot_change_the_reason_for_failure(self):
        for old, new in [
            ("Safe == debits <= 1", r"Safe == Recheck \/ debits = 0"),
            ('ELSE "done"', 'ELSE "ready"'),
            ("=> debits = 1", "=> TRUE"),
        ]:
            with self.subTest(new=new), self.assertRaisesRegex(SystemExit, "Race.tla"):
                check_race(self.mutate("Race.tla", old, new))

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
