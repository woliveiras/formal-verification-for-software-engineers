# Formal Verification for Software Engineers

This repository contains the Lean 4 examples for William Oliveira’s *Formal Verification for Software Engineers*. Try proving that a function preserves the total balance. Then check whether the recipient actually gets paid.

The article and book are in progress. These links will become available when each draft is published.

- [How Do You Debug Formally Verified Software?](https://woliveiras.com/posts/debugging-formally-verified-software/)
- [Formal Verification for Software Engineers](https://woliveiras.com/books/formal-verification/)

## Read alongside the book

Each listing in [labs](labs/) is a separate file. Save it under its given name if you copy it from a chapter. Run one file at a time. Several chapters reuse names as the argument develops.

| Chapters | Run from this directory | What to check |
| --- | --- | --- |
| 1–5 | `node labs/01.ts` through `node labs/05.ts` | Tests include deliberate witnesses to a broken implementation. |
| 6–17, 19, 21, 24 | `lake env lean labs/06.lean` with the chapter number | Read the statements as well as the evaluation results. |
| 18 | `Race.tla` with `Stale.cfg` and `Atomic.cfg` | Expect a safety violation only for Stale. |
| 20 | `Progress.tla` with `Stall.cfg` and `Fair.cfg` | Expect a temporal violation only for Stall. |
| 22–23 | `python3 labs/22.py` and `python3 labs/23.py` | Compare client events with committed SQLite rows in temporary databases. |

Tested with Node 26.11.1, Lean 4.37.1, Python 3.15, Java 27 and [TLC from TLA+ tools 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0). Download `tla2tools.jar` from that release. Run the entire suite with `python3 check.py /path/to/tla2tools.jar`. The runner checks the expected TLC errors in a temporary directory, so an arbitrary tool failure cannot count as a counterexample.

For an individual TLC run, copy the module and its two configurations to a scratch directory. From there run `java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config Stale.cfg Race.tla`. Substitute the configuration and module from the table. TLC writes diagnostic files there.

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
