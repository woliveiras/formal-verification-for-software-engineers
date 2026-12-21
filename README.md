# Formal Verification for Software Engineers

This repository contains the Lean 4 examples for William Oliveira’s *Formal Verification for Software Engineers*. Try proving that a function preserves the total balance. Then check whether the recipient actually gets paid.

Each link will work once its page is live on the blog.

- [Should We Design Programming Languages for Coding Agents?](https://woliveiras.com/posts/debugging-formally-verified-software/)
- [Formal Verification for Software Engineers](https://woliveiras.com/books/formal-verification/)

## Read alongside the book

For practice, start with an empty file in a separate directory such as `practice/`. For a reference run, use the complete [lab](labs/) as it stands. Appending a chapter block to the reference file can redeclare names. Some pages reveal a file in stages. Append the blocks bearing the same filename in reading order, including the worked solutions when you are ready to compare them. Run one file at a time. Several chapters reuse names as the argument develops.

| Chapters | Run from this directory | What to check |
| --- | --- | --- |
| 1–5 | `node labs/01.ts` through `node labs/05.ts` | Tests include deliberate witnesses to a broken implementation. |
| 6–17, 19, 21, 24 | `lake env lean labs/06.lean` with the chapter number | Read the statements as well as the evaluation results. |
| 18 | `Race.tla` with `Stale.cfg` and `Atomic.cfg` | Expect a safety violation only for Stale. |
| 20 | `Progress.tla` with `Stall.cfg` and `Fair.cfg` | Expect a temporal violation only for Stall. |
| 22–23 | `python3 labs/22.py` and `python3 labs/23.py` | Compare client events with committed SQLite rows in temporary databases. |

Tested with Node 26.11.1, Lean 4.37.1, Python 3.15, Java 27 and [TLC from TLA+ tools 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0). Download `tla2tools.jar` from that release. Run the entire suite with `python3 check.py /path/to/tla2tools.jar`. The runner checks the expected TLC errors in a temporary directory, so an arbitrary tool failure cannot count as a counterexample.

For an individual TLC run, copy the module and its two configurations to a scratch directory. From there run `java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config Stale.cfg Race.tla`. Substitute the configuration and module from the table. TLC writes diagnostic files there.

## Practice and final project

For [chapter 13](https://woliveiras.com/books/formal-verification/chapters/from-requirements-to-theorems/), compare the two witnesses at the end of `labs/13.lean`. Try the stricter bound in a copy. Check which declaration fails first and restore the original after the experiment.

In [chapter 14](https://woliveiras.com/books/formal-verification/chapters/verifying-a-money-transfer/), run the five checks after `preserves_total`. Compare them with the last example in [14.lean](labs/14.lean). Which check would catch a credit that overwrites Bob’s balance?

In [chapter 15](https://woliveiras.com/books/formal-verification/chapters/making-invalid-states-unrepresentable/), stop at the full-balance evaluation in [15.lean](labs/15.lean). Try to make it print `none` while keeping `restore` intact. Then restore the original guard and prove `accepted` and `rejected`. The audit checks both statements against the original bounds and checks the debit for a full withdrawal.

In [chapter 16](https://woliveiras.com/books/formal-verification/chapters/composing-verified-components/), stop at `history_total` in [16.lean](labs/16.lean). Could the history preserve the total and still discard a payment? Write equations for an empty list and a single step before checking the last example.

For [chapter 19](https://woliveiras.com/books/formal-verification/chapters/retries-idempotency-and-concurrency/), start with the first block on the page. Stop before the two evaluations of the first request and its retry. Predict what happens if a new entry gets the wrong reply. The full lab includes `fresh` and `seen`. The verifier checks the resulting ledger and reply together, including insertion into a nonempty ledger. Run `python3 -m unittest -v test_check` to check the verifier itself. This Python step is optional when working through just the Lean exercises.

- [Boundary.lean](labs/Boundary.lean) is the second patch for chapter 24. Stop before `Required` and write the review first.
- [Stock.lean](labs/Stock.lean) implements the inventory contract and proves conservation for finite histories. [StockReview.lean](labs/StockReview.lean) tests a two-order proposal, gives a counterexample and proves the serial bound.
- [Discovery.lean](labs/Discovery.lean) accompanies the [tactics guide](https://woliveiras.com/books/formal-verification/appendices/tactics/). Use `exact?` and `apply?` to find candidates and check their types before using them.
- [Logic.lean](labs/Logic.lean) and [Tactics.lean](labs/Tactics.lean) are the runnable examples for the reference pages.

Run each with `lake env lean labs/Stock.lean`, substituting the name of the file. The runner also repeats both chapter 18 configurations with three workers in a temporary copy.

The [last exercise](https://woliveiras.com/books/formal-verification/appendices/stock-reservations/) starts at `firstOnly` and `skipSecond`. Stop after the first comparison in each file. Find orders that distinguish the candidates before opening the remaining examples. Test zero admission separately from unchanged counts. Prove `process_empty`, `process_next`, `approval_rule` and `serial_rule`. Predict what `firstTwo` does with three orders of one unit each. Check the release contract and `undo` in your copy of the stock model. The verifier checks the empty history, the recursive step, the approval policy and the serial calculation separately. It also checks concrete two-order cases outside the labs. The mutation tests compile each faulty candidate with its own weaker proof before requiring the independent audit to reject it.

## Check your own final project

Run `python3 check.py --practice practice` from the repository root, replacing the last argument with your working directory. This uses Python and Lean. The command appends checks in memory and leaves your files alone. Run it on your own code. The full suite with a JAR checks the reference files in `labs/`.

| File | Expected declarations |
| --- | --- |
| Stock.lean | `correct`, `conserve`, `capacity`, `zero_rejected`, `process_empty`, `process_next`, `still_conserves`, `two_conserve` |
| StockReview.lean | `one_fits`, `oversold`, `serial_bound`, `parallel_rule`, `approval_rule`, `serial_rule`, `still_bounded` |
| Release.lean if present, otherwise Stock.lean | `release_rule` and `undo`. A separate file must include the stock model and `correct`. |
| Equivalence.lean if present | `same_policy` for every approval function |

Use the names and argument order in the [project](https://woliveiras.com/books/formal-verification/appendices/stock-reservations/). Stock may be a two-field record or a pair with free units first. For a different name, supply an alias such as `theorem conserve (s : Stock) (q : Nat) : total (reserve s q) = total s := keepsStock s q`. The checker accepts both forms of `approval_rule` from [Equivalence.lean](labs/Equivalence.lean) using the verified implication from cases to the equation. It checks named statements, their axioms and selected inputs. It ignores printed values in practice mode. A different interface or a different formulation may require a wrapper proof. Check your reasoning about customer outcomes and deployment separately.

[Notation.lean](labs/Notation.lean) accompanies the logic guide. Compare the types of `!=` and `≠` before using an inequality to derive a contradiction.

## What the verifier checks

Run `python3 check.py /path/to/tla2tools.jar` from the repository root. Each Lean file runs independently. The TypeScript and Python labs run their own assertions. For proof chapters, the runner appends checks from [obligations.py](obligations.py) in memory. Lean must accept the named proofs at the expected types. Chapter 14, for example, has to satisfy the original debit, credit and rejection rules even if someone changes the chapter’s own definition of `Contract`.

The runner requests axiom reports for the required proofs. It rejects missing reports, `sorryAx` and dependencies outside the standard principles `propext`, `Quot.sound` and `Classical.choice`. Both Race runs check `Safe`. Atomic also checks `Completed`, which requires one debit when all workers finish. The runner repeats Atomic with a write that skips every debit and expects a violation of `Completed`. Both Progress runs check `EventuallyPaid`. The runner compares the small Progress module with a reference, ignoring whitespace between tokens. Review that reference when changing the model so that the fairness assumption cannot silently become the conclusion.

The full command also runs the regression tests. Run `python3 -m unittest -v test_check` to exercise the verifier separately. These tests deliberately remove proofs, change requirements and drop TLC properties in temporary copies. The chapter 13 test repeats the stricter bound with the auxiliary proof repaired. The interior witness must still work and the full-balance witness must fail. The chapter 15 test changes the validator and its local claims together. The independent audit must reject that version. These tests need Lean but no Java runtime.

When revising a chapter, review its expected statement separately from the implementation. A passing run checks the named results and selected examples. It cannot tell whether an assumption about a service is justified. If you change a theorem for a book exercise, run that file on its own first. The suite expects the published exercise’s starting point.

## Run the original transfer model

Open this directory as the project root. Install [Elan](https://lean-lang.org/install/manual/) if needed. The local `lean-toolchain` selects Lean 4.37.1. Lake ships with Lean. The Lean files use only Lean’s standard distribution.

```sh
lean --version
lake build
lake env lean Audit.lean
```

Lake checks every proof and example in [Transfer.lean](Transfer.lean) with warnings treated as errors. A successful build includes the counterexample. A failed proof attempt alone would leave the claim open.

| Chapter | Check | Expected result |
| --- | --- | --- |
| 9 | `noop_preserves_total` | Returning the inputs preserves their sum. |
| 12 | `noop_counterexample` | For balances 100 and 0, transferring 10 leaves the recipient with 0. |
| 13 | `Valid` | A positive amount up to the available balance is admissible. |
| 14 | `exact_result`, `rejected_unchanged`, `preserves_total` | The corrected function gives 90 and 10, leaves invalid requests unchanged and preserves the total for all inputs. |

[Audit.lean](Audit.lean) prints the axioms used by each result. In this version the first four use none. The last uses `propext`. Investigate any change, particularly `sorryAx`, which can stand in for a missing proof.

The inputs represent two distinct accounts in whole units, with no fees. Natural number subtraction stops at zero, so the guard matters. The original transfer function returns balances only. It models neither a response status nor durable writes, retries or concurrent workers.
