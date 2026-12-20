# Game-Proof Specification Theory, Bounded-Syntax Anti-Exploit Bounds, and the Discrete-Dimension / Fixed-Radix Oscillation Dichotomy for Erdos Problem #142

**Status:** Preprint / formal artifact (not peer reviewed). **Erdős Problem #142 remains OPEN.**  
**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art` · [`github.com/0thernes`](https://github.com/0thernes)

## What the nine statements establish

The [claim ledger](CLAIMS.md) maps five topics to the nine [formal statements](Challenge.lean) and their [proofs](Solution.lean). These results concern the specification of asymptotic questions and two model constructions. The asymptotic equivalent of the progression-free extremal function remains unknown here.

1. **Existence alone is weak.** For a nonnegative target one may take the target itself. For a strictly positive target the theorem also supplies an asymptotically equivalent function differing at every input.
2. **Finite tests can be memorized.** A table reproduces an arbitrary finite prefix while retaining the asymptotics of a nonnegative fallback.
3. **Bounded syntax has finite capacity.** The enumeration and pigeonhole argument assumes a family whose distinct members cannot share an asymptotic representative. Four example expressions have sizes 1, 5, 11 and 23.
4. **Discrete dimension has an exact rounding cost.** For positive rational parameters and integer $d\ge1$, the minimum excess is zero at the integer resonance and $\alpha/(4(d+1))$ at the half-integer point. The latter value is attained at $m=d+1$.
5. **Fixed radix produces persistent jumps.** For integer $M\ge2$ and positive rational $\lambda\ne1$, the count has no positive smooth-adjacent equivalent. The ninth statement bounds the relative floor-log error by showing $1\le\varepsilon k$ eventually for $k=\lfloor\log_M N\rfloor$ and each positive rational $\varepsilon$.

## Verification scope

- [VerifyAxioms.lean](VerifyAxioms.lean) prints dependencies for nine solution declarations and nine [adversarial examples](AdversarialTests.lean). The 18 reports cover those names. The CI command prints the reports without automatically enforcing an axiom allowlist.
- [PalomarChallenge.lean](PalomarChallenge.lean) contains nine intentional `by sorry` placeholders for the [comparator](comparator.json). The [Palomar solution](PalomarSolution.lean) contains none. The challenge is outside the [default build targets](lakefile.toml).
- The [historical audit](six_kernel_receipt.txt) records an eight-file scan, six checking modes and two tamper tests. The repository now tracks ten Lean files. The nanoda run reports 4,644 declarations, no typechecking errors and one pretty-printer error while printing axioms. The paper’s eight-module count describes the earlier audit. Its reference to zero errors applies to typechecking. The [replay notes](REPLICATION.md) distinguish the historical 12 export targets from the later run with 18.
- The [Python verifier](verify_gameproof_oscillation.py) checks finite instances. See the [paper](paper/GameProofSpec_Oscillation_Erdos142.pdf), [source](paper/GameProofSpec_Oscillation_Erdos142.tex) and [limitations](LIMITATIONS.md).

## Quickstart

Use the pinned Lean 4.35.0 toolchain. These two commands require no helper outside the repository.

~~~sh
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
~~~

[Replay instructions](REPLICATION.md) cover the separate Python checks, their generated receipt and the external tools used for the historical audit.

## Identifiers and workflow history
- **Zenodo DOI (`v1.0.0`):** [`10.5281/zenodo.25240338`](https://doi.org/10.5281/zenodo.25240338) (Concept DOI: [`10.5281/zenodo.25240337`](https://doi.org/10.5281/zenodo.25240337))

- **GitHub Release (`v1.0.0`):** [`releases/tag/v1.0.0`](https://github.com/0thernes/erdos-142-gameproof-oscillation/releases/tag/v1.0.0)
- [GitHub v1.0.1](https://github.com/0thernes/erdos-142-gameproof-oscillation/releases/tag/v1.0.1) is the 15 December 2026 maintenance release at [`e1be4eaf01`](https://github.com/0thernes/erdos-142-gameproof-oscillation/commit/e1be4eaf011388dab4167648af1ada0baea2b039). The formalization and archived paper retain version `1.0.0`. The [changelog](CHANGELOG.md) tracks subsequent corrections on `main`.
- [Main verification](https://github.com/0thernes/erdos-142-gameproof-oscillation/actions/workflows/ci.yml) · [Palomar preflight](https://github.com/0thernes/erdos-142-gameproof-oscillation/actions/workflows/palomar-preflight.yml)
