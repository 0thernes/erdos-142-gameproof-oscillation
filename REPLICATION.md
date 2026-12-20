# Reproduce the published checks

Run from the root of a clean checkout with Git, the pinned Lean 4.35.0 toolchain and Python 3. Use `python3` in place of `python` when needed. Record the revision before interpreting any output.

~~~sh
git rev-parse HEAD
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
~~~

Expect nine `Solution` reports and nine `AdversarialTests` reports. Inspect the lists for any dependency outside `propext`, `Classical.choice` and `Quot.sound`. Treat an unexpected name, missing report or additional axiom as an audit failure. The CI command treats warnings as errors but does not parse the axiom lists.

## Exact arithmetic

Use a disposable copy of the verifier. It writes `exact_rational_verification_receipt.json` beside itself and includes elapsed time. Running it in the checkout replaces a tracked receipt. Copy `verify_gameproof_oscillation.py` alone into an empty directory, change to that directory and run

~~~sh
python -I -B verify_gameproof_oscillation.py
~~~

Compare the JSON with the [published receipt](exact_rational_verification_receipt.json), excluding `elapsed_s`. The checks include 14,400 free-base cases and 225 fixed-radix jumps. The finite sample does not certify the infinite assertions.

## Separate checks

- [Palomar preflight](.github/workflows/palomar-preflight.yml) uses the pinned external workflow and [nine target names](comparator.json). The isolated challenge deliberately leaves their proofs open. The corresponding proofs are in [PalomarSolution.lean](PalomarSolution.lean).
- The [six-mode receipt](six_kernel_receipt.txt) records a historical audit including export checkers and two negative controls. Its orchestration helper `run_six_kernels_titan.py` and export binaries are external prerequisites. A checkout alone cannot repeat that full audit. The receipt records one nanoda pretty-printer error and zero typechecking errors.
- To rebuild the manuscript, copy the [paper directory](paper/) to a separate location and run `tectonic GameProofSpec_Oscillation_Erdos142.tex` there. Generated PDF metadata can vary.
- The [checksum list](CHECKSUMS.sha256) covers the other 49 tracked files. From a pristine checkout with GNU coreutils, run `sha256sum --check --strict CHECKSUMS.sha256` before generating any local outputs.
