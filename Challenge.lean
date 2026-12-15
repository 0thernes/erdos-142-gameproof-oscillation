-- SPDX-License-Identifier: Apache-2.0
module
public import GameProofSpec

/-!
# Palomar Challenge Specification — Game-Proof Specifications, Bounded-Syntax Anti-Exploit Theorem & Discrete-Dimension / Fixed-Radix Oscillation Dichotomy for Erdős Problem #142

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Zero-`sorry` specification of all 9 main theorem statements in `Challenge`:
  1. `Spec_naive_existential_spec_vacuous`
  2. `Spec_finite_table_lookup_exploit`
  3. `Spec_allExprsLe_complete`
  4. `Spec_bounded_syntax_defeats_infinite_family`
  5. `Spec_classical_asymptotics_tiny_size`
  6. `Spec_discrete_dim_resonance_exact_zero`
  7. `Spec_discrete_dim_antiresonance_exact_quarter_inv`
  8. `Spec_fixed_radix_literal_asymptotic_impossible`
  9. `Spec_fixed_radix_log_asymptotic_succeeds`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Challenge

open GameProofSpec

/-- Spec 1: Unguarded existential `∃ f, r ~ f` is trivially vacuous (`f := r`), and even
    forbidding `f N = r N` everywhere is defeated by `f N = (1 + 1/(N+1)) r N`. -/
def Spec_naive_existential_spec_vacuous : Prop :=
  (∀ (r : Nat → R), (∀ N, 0 ≤ r N) → ∃ f : Nat → R, AsymptoticEq r f) ∧
  (∀ (r : Nat → R), (∀ N, 0 < r N) → ∃ f : Nat → R, (∀ N, f N ≠ r N) ∧ AsymptoticEq r f)

/-- Spec 2: Finite lookup tables defeat arbitrary finite-prefix tests while remaining
    asymptotically equivalent to any nonnegative fallback. -/
def Spec_finite_table_lookup_exploit : Prop :=
  ∀ (M : Nat) (r fallback : Nat → R), (∀ N, 0 ≤ fallback N) →
    ∃ tbl : List R,
      tbl.length = M ∧
      (∀ N : Nat, N < M → tableLookup tbl fallback N = r N) ∧
      AsymptoticEq (tableLookup tbl fallback) fallback

/-- Spec 3: Complete constructive enumeration of every elementary `ExpLogExpr` of size `≤ B`. -/
def Spec_allExprsLe_complete : Prop :=
  ∀ (B : Nat) (e : ExpLogExpr), exprSize e ≤ B → e ∈ allExprsLe B

/-- Spec 4: Finite-cardinality anti-exploit theorem: NO fixed complexity budget `B` under ANY
    semantic evaluator can match every member of an infinite pairwise asymptotically distinct family. -/
def Spec_bounded_syntax_defeats_infinite_family : Prop :=
  ∀ (eval : ExpLogExpr → (Nat → R)) (B : Nat) (F : Nat → (Nat → R)),
    (∀ i j : Nat, ∀ g : Nat → R, AsymptoticEq (F i) g → AsymptoticEq (F j) g → i = j) →
    ∃ m : Nat, m ≤ (allExprsLe B).length ∧
      ∀ e : ExpLogExpr, exprSize e ≤ B → ¬ AsymptoticEq (F m) (eval e)

/-- Spec 5: All genuine classical Erdős #142 asymptotic templates lie strictly inside `exprSize ≤ 25`. -/
def Spec_classical_asymptotics_tiny_size : Prop :=
  exprSize exprLinear = 1 ∧
  exprSize exprRoth = 5 ∧
  exprSize exprBehrend = 11 ∧
  exprSize exprKelleyMeka = 23 ∧
  exprSize exprBehrend ≤ 25 ∧
  exprSize exprKelleyMeka ≤ 25

/-- Spec 6: Free-base Behrend log-loss `α m + β x / m` hits exact excess `0` at integer resonances `x_d = (α/β) d^2`. -/
def Spec_discrete_dim_resonance_exact_zero : Prop :=
  ∀ {α β : Rat}, 0 < α → 0 < β → ∀ {d : Nat}, 1 ≤ d →
    let xd : Rat := (α / β) * ((d * d : Nat) : Rat)
    behrendLoss α β xd d = 2 * α * (d : Rat) ∧
    ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xd m - 2 * α * (d : Rat) =
        α * (((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat))) / (m : Rat) ∧
      2 * α * (d : Rat) ≤ behrendLoss α β xd m

/-- Spec 7: At half-integer antiresonances `x_{d+1/2} = (α/β)(d + 1/2)^2`, EVERY `m ≥ 1` has
    exact excess `α(2m - 2d - 1)^2 / (4m) ≥ α / (4(d + 1))`, uniquely attained at `m = d + 1`. -/
def Spec_discrete_dim_antiresonance_exact_quarter_inv : Prop :=
  ∀ {α β : Rat}, 0 < α → 0 < β → ∀ {d : Nat}, 1 ≤ d →
    let xh : Rat := (α / β) * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2))
    let smooth : Rat := α * (2 * (d : Rat) + 1)
    behrendLoss α β xh (d + 1) - smooth = α / (4 * ((d + 1 : Nat) : Rat)) ∧
    ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xh m - smooth =
        α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) / (4 * (m : Rat)) ∧
      α / (4 * ((d + 1 : Nat) : Rat)) ≤ behrendLoss α β xh m - smooth

/-- Spec 8: Fixed-radix permanent oscillation barrier: for EVERY `M ≥ 2` and `0 < λ ≠ 1`,
    NO strictly positive smooth-adjacent function `g` (`g(N+1) ~ g(N)`) can satisfy literal `E_{M,λ} ~ g`! -/
def Spec_fixed_radix_literal_asymptotic_impossible : Prop :=
  ∀ {M : Nat}, 2 ≤ M → ∀ {lam : Rat}, 0 < lam → lam ≠ 1 →
    (∀ k : Nat, fixedRadixCount M lam (M ^ (k + 1)) = R.ofRat lam * fixedRadixCount M lam (M ^ (k + 1) - 1)) ∧
    ∀ g : Nat → R, (∀ N, 0 < g N) → SmoothAdjacentRatio g →
      ¬ AsymptoticEq (fixedRadixCount M lam) g

/-- Spec 9: Log-asymptotic equivalence succeeds cleanly where literal `~` fails (`1 / ⌊log_M N⌋ → 0`). -/
def Spec_fixed_radix_log_asymptotic_succeeds : Prop :=
  ∀ {M : Nat}, 2 ≤ M →
    ∀ ε : Rat, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      let k := floorLog M N
      1 ≤ k ∧ ((k + 1 : Nat) : Rat) - (k : Rat) ≤ ε * (k : Rat)

end Challenge
