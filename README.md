# Game-Proof Specification Theory, Bounded-Syntax Anti-Exploit Bounds, and the Discrete-Dimension / Fixed-Radix Oscillation Dichotomy for Erdos Problem #142

**Status:** Preprint / formal artifact (not peer reviewed). **Erdős Problem #142 remains OPEN.**  
**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art` · [`github.com/0thernes`](https://github.com/0thernes)

## Headline Theorems (All 9 Machine-Checked in Zero-Mathlib Lean 4.35.0)
1. **Unguarded Existential Vacuity (`proof_naive_existential_spec_vacuous`)**: `∃ f, r ~ f` is trivially vacuous (`f := r`), and even forbidding `f N = r N` everywhere is defeated by `(1 + 1/(N+1)) r N`.
2. **Finite Lookup-Table Exploit (`proof_finite_table_lookup_exploit`)**: Memorized length-$M$ lookup tables match any target identically on `[0, M)` while remaining asymptotically equivalent to any fallback.
3. **Constructive Grammar Enumeration & Anti-Exploit Pigeonhole (`proof_allExprsLe_complete`, `proof_bounded_syntax_defeats_infinite_family`, `proof_classical_asymptotics_tiny_size`)**: No fixed `ExpLogExpr` size budget $B$ under any evaluator can represent an infinite pairwise asymptotically distinct family, whereas all classical Erdős #142 templates fit strictly inside $B = 25$ (Linear = 1, Roth = 5, Behrend = 11, Kelley–Meka = 23).
4. **Free-Base Behrend Resonance & Antiresonance (`proof_discrete_dim_resonance_exact_zero`, `proof_discrete_dim_antiresonance_exact_quarter_inv`)**: At $x_d = (\alpha/\beta)d^2$, exact excess is $0$; at $x_{d+1/2} = (\alpha/\beta)(d+1/2)^2$, exact global minimum excess is $\frac{\alpha}{4(d+1)} = \Theta(1/\sqrt{\log N})$ uniquely at $m = d+1$ (strictly beating $m=d$ and vanishing as $d \to \infty$, refuting the folklore $O(1)$ free-base misconception).
5. **Fixed-Radix Permanent Oscillation Impossibility vs. Log-Asymptotic Recovery (`proof_fixed_radix_literal_asymptotic_impossible`, `proof_fixed_radix_log_asymptotic_succeeds`)**: For every radix $M \ge 2$ and $0 < \lambda \neq 1$, **no** positive smooth-adjacent function $g$ ($g(N+1) \sim g(N)$) can satisfy literal $E_{M,\lambda} \sim g$, while log-asymptotic equivalence succeeds cleanly ($1/\lfloor\log_M N\rfloor \to 0$).

## Verification Summary
- **Lean 4.35.0 (Zero Mathlib)**: 8 modules, 0 warnings, 0 `sorry`, 0 custom axioms (`[propext, Classical.choice, Quot.sound]` only).
- **6/6 Independent Kernels PASS**: `lean -DwarningAsError=true` (18 decls), `leanchecker`, `leanchecker-paranoid`, `con-leche --verified` (4,295 decls), `con-ron --verified` (4,295 decls), `nanoda_bin` (4,644 decls, 1.83s, 0 errors).
- **2/2 Live Negative Tamper Tests REJECTED**: false theorem (`lean`, exit 1) + custom axiom (`nanoda_bin`, exit 1).
- **Independent Exact-Rational Python Oracle**: `verify_gameproof_oscillation.py` PASS (14,625 exact checks in 0.08s, zero floats).
- **AMS-LaTeX White Paper**: [`paper/GameProofSpec_Oscillation_Erdos142.pdf`](./paper/GameProofSpec_Oscillation_Erdos142.pdf) (5 pages, 0 Tectonic warnings) + tested clean arXiv bundle [`paper/arxiv_GameProofSpec_Oscillation_Erdos142.tar.gz`](./paper/arxiv_GameProofSpec_Oscillation_Erdos142.tar.gz).


## Persistent Identifiers & Live CI
- **Zenodo DOI (`v1.0.0`):** [`10.5281/zenodo.25240338`](https://doi.org/10.5281/zenodo.25240338) (Concept DOI: [`10.5281/zenodo.25240337`](https://doi.org/10.5281/zenodo.25240337))
- **ORCID Synced:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) (auto-synced via DataCite)
- **GitHub Release (`v1.0.0`):** [`releases/tag/v1.0.0`](https://github.com/0thernes/erdos-142-gameproof-oscillation/releases/tag/v1.0.0)
- **Live Ubuntu CI Run:** [`actions/runs/49482686587`](https://github.com/0thernes/erdos-142-gameproof-oscillation/actions/runs/49482686587) (PASS)
- **Software Heritage:** Queued (pending anonymous API cooldown; public origin `https://github.com/0thernes/erdos-142-gameproof-oscillation`)

## Quickstart
```powershell
lake build
python ..\run_six_kernels_titan.py .
python verify_gameproof_oscillation.py
```
