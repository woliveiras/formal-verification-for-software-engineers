# Formal Verification for Software Engineers

Use these examples to turn a requirement into a Lean 4 theorem, test a change against an independent specification and investigate a retry that leaves two instructions in a ledger.

The reading links will work once the pages are live. You can run the examples before then.

- [Programming Languages for AI Coding Agents: Beyond Generation Speed](https://woliveiras.com/posts/debugging-formally-verified-software/) uses [Review.lean](Review.lean) and [the SQLite experiment](labs/23.py).
- [Formal Verification for Software Engineers](https://woliveiras.com/books/formal-verification/) starts with a passing test in [01.ts](labs/01.ts).

## Run one example

Install [Elan](https://lean-lang.org/install/manual/). The project's `lean-toolchain` selects Lean 4.37.1. Lake ships with Lean. These examples use the standard distribution. From a Unix-like terminal with Git installed, run the following commands. If you've already cloned the repository, start at `lean --version` from its root.

```sh
git clone https://github.com/woliveiras/formal-verification-for-software-engineers.git
cd formal-verification-for-software-engineers
lean --version
lake env lean labs/06.lean
```

Elan may download Lean on the first run. Expect the pairs `(1, 0)`, `(100, 0)` and `(100, 7)` followed by two type queries. Each call returns its original balances. Try changing the amount in a copy. To check the article's proofs, run `lake env lean Review.lean`. Success is silent.

Create `practice/` once with `mkdir practice`. To see an unfinished goal, copy `labs/09.lean` to a fresh `practice/09.lean` and delete only `rfl` from the first proof. Run `lake env lean practice/09.lean`. Find the equality after `⊢` in the unsolved goal. Restore `rfl` and run the same command. The trace still prints the goal as it stood before that tactic, but the error disappears.

## Read alongside the book

For an exercise, start with an empty file in `practice/`. Append blocks with the same filename in reading order. Keep either your answer or the worked solution for each declaration. The [reference labs](labs/) already include the answers. Use the revision linked in the book if you're following a particular edition.

| Chapters | Run from this directory | What to check |
| --- | --- | --- |
| 1–5 | `node labs/01.ts` through `node labs/05.ts` | Tests include deliberate witnesses to a broken implementation. |
| 6–17, 19, 21, 24 | `lake env lean labs/06.lean` with the chapter number | Read the statements as well as the evaluation results. |
| 18 | `Race.tla` with `Stale.cfg` and `Atomic.cfg` | Expect a safety violation only for Stale. |
| 20 | `Progress.tla` with `Stall.cfg` and `Fair.cfg` | Expect a temporal violation only for Stall. |
| 22–23 | `python3 labs/22.py` and `python3 labs/23.py` | Compare client events with committed SQLite rows in temporary databases. |

The additional [Strict.lean](labs/Strict.lean) experiment in chapter 15 tests a changed admission rule. Run it separately from `15.lean`.

Tested with Node 26.11.1, Lean 4.37.1, Python 3.15, Java 27 and [TLC from TLA+ tools 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0). Download `tla2tools.jar` from that release. Run the entire suite with `python3 check.py /path/to/tla2tools.jar`. The runner checks the expected TLC errors in a temporary directory, so an arbitrary tool failure cannot count as a counterexample.

For an individual TLC run, copy the module and its two configurations to a scratch directory. From there run `java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config Stale.cfg Race.tla`. Substitute the configuration and module from the table. TLC writes diagnostic files there.

## Practice and final project

The [tactics guide](https://woliveiras.com/books/formal-verification/appendices/tactics/) uses [Discovery.lean](labs/Discovery.lean) to search for a proof and [Tactics.lean](labs/Tactics.lean) to trace how the goal changes. [Logic.lean](labs/Logic.lean) and [Notation.lean](labs/Notation.lean) cover logical symbols and evidence. Compare the types of `!=` and `≠` before using an inequality to derive a contradiction. Run any of these with `lake env lean labs/Discovery.lean`, substituting the filename.

- To check a boundary, compare the two witnesses in [chapter 13](https://woliveiras.com/books/formal-verification/chapters/from-requirements-to-theorems/) and the examples in [chapter 14](https://woliveiras.com/books/formal-verification/chapters/verifying-a-money-transfer/). Try the strict guard in [chapter 15](https://woliveiras.com/books/formal-verification/chapters/making-invalid-states-unrepresentable/).
- To review a history, stop at `history_total` in [chapter 16](https://woliveiras.com/books/formal-verification/chapters/composing-verified-components/) and ask whether a payment could be missing. In [chapter 19](https://woliveiras.com/books/formal-verification/chapters/retries-idempotency-and-concurrency/), compare the ledger and the reply separately.
- To review a patch, stop before `Required` in [Boundary.lean](labs/Boundary.lean) and write down a request that settles the review.
- For the [final project](https://woliveiras.com/books/formal-verification/appendices/stock-reservations/), write your own files before opening [Stock.lean](labs/Stock.lean), [StockReview.lean](labs/StockReview.lean) and [Equivalence.lean](labs/Equivalence.lean). Test a refusal followed by an affordable request. Can your proof detect an implementation that skips the second customer?

## Check your own final project

Run `python3 check.py --practice practice` from the repository root, replacing the last argument with your working directory. This uses Python and Lean. The command appends checks in memory and leaves your files alone. Run it on your own code. The full suite with a JAR checks the reference files in `labs/`.

| File | Expected declarations |
| --- | --- |
| Stock.lean | `correct`, `conserve`, `capacity`, `zero_rejected`, `process_empty`, `process_next`, `still_conserves`, `two_conserve` |
| StockReview.lean | `one_fits`, `oversold`, `serial_bound`, `parallel_rule`, `approval_rule`, `serial_rule`, `still_bounded` |
| Release.lean if present, otherwise Stock.lean | `release_rule` and `undo`. A separate file must include the stock model and `correct`. |
| Equivalence.lean if present | `same_policy` for every approval function |

Use the names and argument order in the [project](https://woliveiras.com/books/formal-verification/appendices/stock-reservations/). Use a two-field record with `deriving Repr, DecidableEq` or `abbrev Stock := Nat × Nat` with free units first. For a different name, supply an alias such as `theorem conserve (s : Stock) (q : Nat) : total (reserve s q) = total s := keepsStock s q`. A different interface can require a wrapper proof.

- `Fits s q` must agree with `0 < q ∧ q ≤ s.1` for every stock and quantity. If the two rules differ in form, prove `fits_rule (s : Stock) (q : Nat) : Fits s q ↔ 0 < q ∧ q ≤ s.1`. The checker uses this equivalence when checking `correct` and `undo`. Include it in a separate release file too if necessary.
- In `release_rule`, put the successful branch first with `0 < q ∧ q ≤ s.2` as the condition. The checker uses `fits_rule` only for reservations.
- For `oversold`, prove `parallelHolds 3 2 2 > 3`, its equivalent negated bound or the exact equality to four.
- For `approval_rule`, the checker accepts the equation, the two implications in [Equivalence.lean](labs/Equivalence.lean) or an equation that tests both positivity and availability. It uses checked implications to recover the original quantity rule.

If your file compiles alone, check for warnings with `lake env lean -DwarningAsError=true practice/Stock.lean`. The verifier reads an in-memory copy from `<stdin>`. A line beyond the end of your file belongs to the checks appended to it. Read the name and expected type at the first mismatch. A different spelling may call for a wrapper. An unexpected result on a concrete order calls for a closer look at the implementation.

The checker ignores printed values in practice mode. It can't evaluate your review of customer outcomes or the deployed service. Run it only on code you trust.

## What the verifier checks

Run `python3 check.py /path/to/tla2tools.jar` from the repository root. Each Lean file runs independently. The TypeScript and Python labs run their own assertions. For proof chapters, the runner appends checks from [obligations.py](obligations.py) in memory. Lean must accept the named proofs at the expected types. Chapter 14, for example, has to satisfy the original debit, credit and rejection rules even if someone changes the chapter’s own definition of `Contract`.

The runner requests axiom reports for the required proofs. It rejects missing reports, `sorryAx` and dependencies outside the standard principles `propext`, `Quot.sound` and `Classical.choice`. Both Race runs check `Safe`. Atomic also checks `Completed`, which requires one debit when all workers finish. The runner repeats Atomic with a write that skips every debit and expects a violation of `Completed`. Both Progress runs check `EventuallyPaid`. The runner compares Race and Progress with separate references, ignoring whitespace between tokens. This keeps changes to the transitions and assumptions visible even when the property names stay the same. It requires two debits in the stale trace and repeats both race configurations with three workers.

The full command also runs the regression tests. Run `python3 -m unittest -v test_check` to exercise the verifier separately. These tests deliberately remove proofs, change requirements and drop TLC properties in temporary copies. The chapter 13 test repeats the stricter bound with the auxiliary proof repaired. The interior witness must still work and the full-balance witness must fail. The chapter 15 test changes the validator and its local claims together. The independent audit must reject that version. The SQLite regression retries an older key after another request has committed. It checks both the reply and the stored rows. Another test starts order 42 with key C to catch a client that always retries with A. We also try a competing write just before the first lookup and check that SQLite rejects a direct insert with a duplicate key. These tests need Python with SQLite and Lean but no Java runtime.

When revising a chapter, review its expected statement separately from the implementation. A passing run checks the named results and selected examples. It cannot tell whether an assumption about a service is justified. If you change a theorem for a book exercise, run that file on its own first. The suite expects the published exercise’s starting point.

## Run the original transfer model

The original transfer model lives in a separate module. Build it before importing it in the audit.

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
