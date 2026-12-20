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

## Audit of 20 December 2026

The [historical receipt](six_kernel_receipt.txt) records 18 axiom reports and an export of 12 targets. The archived paper describes that eight-file scan. Its reference to zero errors concerns typechecking. The printer diagnostic remains visible in the receipt.

The later local replay used all 18 names printed by `VerifyAxioms.lean`. To reproduce that selection with the external helper, use a separate disposable checkout. Check the original tree first. Verify that `PalomarChallenge.lean` has exactly nine intentional placeholders and check the nine matching declarations in `PalomarSolution.lean` separately. The legacy helper rejects all placeholders and expects different configuration keys. In the disposable copy only, omit `PalomarChallenge.lean` and add two keys to `comparator.json`. Set `toolchain` to the trimmed contents of `lean-toolchain` and `theorems` to the array of the 18 names following `#print axioms` in file order. Keep all nine remaining Lean files unchanged. Run `python ../run_six_kernels_titan.py .` with the external binaries available. The helper used here had SHA-256 `f78dd77cf8c27d6d01c43a65729203c9b816fc0b1bccc32b68c741c0a6a3f770`.

Both `leanchecker` modes accepted `Challenge`, `Solution` and `AdversarialTests`. For the 18-target export, `con-leche` and `con-ron` each accepted 4,304 declarations. Nanoda checked 4,653 declarations with zero typechecking errors and one pretty-printer error (`Unable to print axioms`). Both negative controls were rejected. The nine Palomar declarations passed separate axiom checks and are outside that export. The declaration counts include dependencies. The number of mathematical statements remains nine.
