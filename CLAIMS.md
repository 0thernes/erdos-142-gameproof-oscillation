# CLAIMS.md — Structured Claim Ledger

| ID | Mathematical Claim | Verification Level | Exact Evidence Artifact |
|---|---|---|---|
| C1 | Unguarded existential `∃ f, r ~ f` vacuous even forbidding `∀ N, f N = r N` | Lean 4.35.0 Kernel (6 kernels, zero Mathlib) | `Solution.lean` (`proof_naive_existential_spec_vacuous`) |
| C2 | Length-`M` finite lookup tables defeat prefix benchmarks while preserving fallback asymptotics | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`proof_finite_table_lookup_exploit`) |
| C3 | Constructive `allExprsLe` completeness, universal bounded-syntax pigeonhole anti-exploit theorem, & classical AST sizes (`1, 5, 11, 23 <= 25`) | Lean 4.35.0 Kernel (6 kernels) + Exact Python Oracle | `Solution.lean` (`proof_allExprsLe_complete`, `proof_bounded_syntax_defeats_infinite_family`, `proof_classical_asymptotics_tiny_size`) |
| C4 | Free-base Behrend exact resonance (`0`) and half-integer antiresonance (`α/(4(d+1))`, uniquely at `m = d+1`) | Lean 4.35.0 Kernel (6 kernels) + 14,400 exact Python checks | `Solution.lean` (`proof_discrete_dim_resonance_exact_zero`, `proof_discrete_dim_antiresonance_exact_quarter_inv`) |
| C5 | Fixed-radix `M`-ary literal `~` impossibility against all positive smooth-adjacent `g` + log-asymptotic recovery | Lean 4.35.0 Kernel (6 kernels) + 225 exact Python checks | `Solution.lean` (`proof_fixed_radix_literal_asymptotic_impossible`, `proof_fixed_radix_log_asymptotic_succeeds`) |
| C6 | Concrete non-vacuity instantiations (`F(i)(N) = i+1`, Cantor `M=3, λ=2`, `d=1` asymmetry `1/8 < 1/4`) | Lean 4.35.0 Kernel (6 kernels) | `AdversarialTests.lean` (9 tests) |
