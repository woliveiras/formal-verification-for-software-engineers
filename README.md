# Formal Verification for Software Engineers

This repository contains the Lean 4 examples for William Oliveira’s *Formal Verification for Software Engineers*. Try proving that a function preserves the total balance. Then check whether the recipient actually gets paid.

The article and book are in progress. These links will become available when each draft is published.

- [How Do You Debug Formally Verified Software?](https://woliveiras.com/posts/debugging-formally-verified-software/)
- [Formal Verification for Software Engineers](https://woliveiras.com/books/formal-verification/)

## Run the examples

Open this directory as the project root. Install [Elan](https://lean-lang.org/install/manual/) if needed. The local `lean-toolchain` selects Lean 4.37.1. Lake ships with Lean. The examples use only Lean’s standard distribution.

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

The inputs represent two distinct accounts in whole units, with no fees. Natural number subtraction stops at zero, so the guard matters. This function returns balances only. It models neither a response status nor durable writes, retries or concurrent workers.
