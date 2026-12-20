# Changelog

All notable changes to `erdos-142-gameproof-oscillation` are documented in this file.

## [Unreleased]

- Corrected two opening module comments. The 18 axiom reports cover nine solution declarations and nine examples illustrating selected statements. The Lean statements and proofs are unchanged.
- Updated [replay instructions](REPLICATION.md) to distinguish the historical audit, the expanded export and the separate Palomar checks.

## [1.0.1] - 2026-12-15

- [GitHub v1.0.1](https://github.com/0thernes/erdos-142-gameproof-oscillation/releases/tag/v1.0.1) is a maintenance release. The original formalization metadata retains version `1.0.0`.

## [1.0.0] - 2026-12-15
- Initial public release of the zero-Mathlib Lean 4.35.0 formalization (`leanprover/lean4:v4.35.0`).
- The historical receipt records six checking modes for Lean 4.35.0 (`lean -DwarningAsError=true`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) and two successful tamper tests. Nanoda reported one pretty-printer error and zero typechecking errors.
- Independent zero-float exact-rational Python verifier (`verify_gameproof_oscillation.py`) verified fresh.
- Publication-grade AMS-LaTeX preprint (`paper/GameProofSpec_Oscillation_Erdos142.pdf`, 0 Tectonic warnings) and clean isolated-build-tested arXiv tarball (`paper/arxiv_GameProofSpec_Oscillation_Erdos142.tar.gz`).
- Full Build Standard for LLMs v1.2.0 and Palomar `formalization.yaml` v0.4 metadata.
