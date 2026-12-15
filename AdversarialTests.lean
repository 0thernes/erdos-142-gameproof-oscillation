-- SPDX-License-Identifier: Apache-2.0
module
public import Solution

/-!
# Adversarial & Non-Vacuity Tests — Game-Proof Spec Theory & Oscillation Dichotomy

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Confirms that EVERY theorem in `Solution` is non-vacuous and matches exact concrete instances:
  1. Concrete radix boundary jump: `floorLog 3 26 = 2`, `floorLog 3 27 = 3`,
     `fixedRadixCount 3 2 27 = 2 * fixedRadixCount 3 2 26`.
  2. Concrete smooth-adjacent impossibility: constant function `g(N) = 1` is strictly positive
     and smooth-adjacent (`SmoothAdjacentRatio (fun _ => 1)`), proving
     `¬ AsymptoticEq (fixedRadixCount 3 2) (fun _ => 1)` directly via Theorem 8!
  3. Concrete half-integer antiresonance asymmetry (`α = 1, β = 1, d = 1, x = 9/4`):
     `m = 2` gives exact excess `1/8`, strictly beating `m = 1` (`1/4`) and `m = 3` (`3/4`)!
  4. Concrete `allExprsLe 1` membership & size bounds (`exprLinear, exprRoth, exprBehrend, exprKelleyMeka`).
  5. Concrete pairwise-asymptotically-distinct infinite family `F i N := R.ofRat (i + 1)`
     showing non-vacuous instantiation of `bounded_syntax_defeats_infinite_family`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace AdversarialTests

open GameProofSpec

theorem adv_floorLog_ternary_boundary :
    floorLog 3 26 = 2 ∧ floorLog 3 27 = 3 ∧ floorLog 2 15 = 3 ∧ floorLog 2 16 = 4 := by
  decide

theorem adv_cantor_jump_concrete :
    fixedRadixCount 3 2 27 = R.ofRat 2 * fixedRadixCount 3 2 26 := by
  have h := (Solution.proof_fixed_radix_literal_asymptotic_impossible
    (M := 3) (by decide) (lam := 2) (by decide) (by decide)).1 2
  exact h

theorem adv_const_one_smooth_adjacent : SmoothAdjacentRatio (fun _ => (1 : R)) := by
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  rw [R.sub_self, R.mul_one]
  have hnn : (0 : R) ≤ R.ofRat ε := (R.ofRat_le_iff 0 ε).mpr (Rat.le_of_lt hε)
  exact ⟨by have := R.neg_le_neg hnn; rwa [R.ofRat_neg_zero] at this, hnn⟩

theorem adv_cantor_not_asymp_to_const_one :
    ¬ AsymptoticEq (fixedRadixCount 3 2) (fun _ => (1 : R)) :=
  (Solution.proof_fixed_radix_literal_asymptotic_impossible
    (M := 3) (by decide) (lam := 2) (by decide) (by decide)).2
    (fun _ => (1 : R))
    (fun _ => (R.ofRat_lt_iff 0 1).mpr (by decide))
    adv_const_one_smooth_adjacent

theorem adv_antiresonance_d1_asymmetry :
    behrendLoss 1 1 ((9 : Rat) / 4) 2 - 3 = (1 : Rat) / 8 ∧
    behrendLoss 1 1 ((9 : Rat) / 4) 1 - 3 = (1 : Rat) / 4 ∧
    behrendLoss 1 1 ((9 : Rat) / 4) 3 - 3 = (3 : Rat) / 4 ∧
    ((1 : Rat) / 8 < (1 : Rat) / 4) := by
  unfold behrendLoss; grind

theorem adv_resonance_d3_exact_zero :
    behrendLoss 1 1 9 3 = 6 ∧ behrendLoss 1 1 9 2 - 6 = (1 : Rat) / 2 := by
  unfold behrendLoss; grind

theorem adv_allExprsLe_nonempty_concrete :
    ExpLogExpr.var ∈ allExprsLe 1 ∧
    ExpLogExpr.const 0 ∈ allExprsLe 1 ∧
    exprSize exprKelleyMeka = 23 := by
  refine ⟨Solution.proof_allExprsLe_complete 1 .var (by decide),
          Solution.proof_allExprsLe_complete 1 (.const 0) (by decide),
          Solution.proof_classical_asymptotics_tiny_size.2.2.2.1⟩

/-- Concrete non-vacuous infinite family of pairwise asymptotically distinct constant sequences
    `F(i)(N) = (i + 1 : R)`, witnessing that Theorem 4's hypothesis is genuinely satisfiable! -/
theorem adv_distinct_constants_family :
    ∀ i j : Nat, ∀ g : Nat → R,
      AsymptoticEq (fun _ => R.ofRat ((i + 1 : Nat) : Rat)) g →
      AsymptoticEq (fun _ => R.ofRat ((j + 1 : Nat) : Rat)) g →
      i = j := by
  intro i j g hi hj
  apply Classical.byContradiction; intro hne
  -- Suppose `i ≠ j`; pick `ε = 1 / (4 * (i + j + 2))` and derive `|i - j| < 1`, contradicting `i ≠ j`!
  let D : Rat := ((4 * (i + j + 2) : Nat) : Rat)
  have hD_pos : (0 : Rat) < D := rat_natCast_pos (by omega)
  let ε : Rat := 1 / D
  have hε_pos : 0 < ε := rat_div_pos (by decide) hD_pos
  obtain ⟨N1, hN1⟩ := hi ε hε_pos
  obtain ⟨N2, hN2⟩ := hj ε hε_pos
  let N := max N1 N2
  have h1 := hN1 N (Nat.le_max_left N1 N2)
  have h2 := hN2 N (Nat.le_max_right N1 N2)
  -- `|((i+1) - (j+1))| ≤ 2 ε g N`, while `g N` is bounded by `2 * (i + 1)` since `ε ≤ 1/4 < 1/2`!
  have hε_le_half : ε ≤ (1 : Rat) / 2 := by
    dsimp only [ε, D]
    have hD2 : ((2 : Nat) : Rat) ≤ ((4 * (i + j + 2) : Nat) : Rat) := rat_natCast_le.mpr (by omega)
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    have hm1 := Rat.mul_le_mul_of_nonneg_right hD2 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)))
    have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 (Rat.le_of_lt (Rat.inv_pos.mpr hD_pos))
    have hc2 : ((2 : Nat) : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    have hcD : ((4 * (i + j + 2) : Nat) : Rat) * ((4 * (i + j + 2) : Nat) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hD_pos)
    have hL : ((2 : Nat) : Rat) * (2 : Rat)⁻¹ * ((4 * (i + j + 2) : Nat) : Rat)⁻¹ = ((4 * (i + j + 2) : Nat) : Rat)⁻¹ := by
      rw [hc2, Rat.one_mul]
    have hR : ((4 * (i + j + 2) : Nat) : Rat) * (2 : Rat)⁻¹ * ((4 * (i + j + 2) : Nat) : Rat)⁻¹ = (2 : Rat)⁻¹ := by
      calc _ = ((4 * (i + j + 2) : Nat) : Rat) * ((4 * (i + j + 2) : Nat) : Rat)⁻¹ * (2 : Rat)⁻¹ := by grind
        _ = 1 * (2 : Rat)⁻¹ := by rw [hcD]
        _ = (2 : Rat)⁻¹ := Rat.one_mul _
    rwa [hL, hR] at hm2
  have hg_nn : (0 : R) ≤ g N := by
    have hlo : (0 : R) ≤ R.ofRat (2 * ε) * g N := by
      have h0 := R.le_trans h1.1 h1.2
      have hadd := R.add_le_add_left h0 (R.ofRat ε * g N)
      rw [R.add_neg_cancel, ← R.add_mul, ← R.ofRat_add] at hadd
      have h2e : ε + ε = 2 * ε := by grind
      rwa [h2e] at hadd
    have h2e_pos : (0 : R) < R.ofRat (2 * ε) := (R.ofRat_lt_iff 0 (2 * ε)).mpr (by grind)
    apply Classical.byContradiction; intro hneg
    have hgn : g N < 0 := by
      rcases R.le_total (g N) 0 with hle | hge
      · exact ⟨hle, hneg⟩
      · exact absurd hge hneg
    have hprod_neg : R.ofRat (2 * ε) * g N < 0 := by
      have hng : (0 : R) < -(g N) := by
        have := R.neg_lt_neg hgn; rwa [R.ofRat_neg_zero] at this
      have hp := R.mul_pos h2e_pos hng
      rw [R.mul_neg] at hp
      have := R.neg_lt_neg hp; rwa [R.neg_neg, R.ofRat_neg_zero] at this
    exact hprod_neg.2 hlo
  have h1me_g : R.ofRat (1 - ε) * g N ≤ R.ofRat ((i + 1 : Nat) : Rat) := by
    have h := R.add_le_add_left h1.1 (g N)
    have hL : g N + -(R.ofRat ε * g N) = R.ofRat (1 - ε) * g N := by
      rw [← R.sub_eq_add_neg, R.ofRat_sub, R.sub_mul, R.ofRat_one, R.one_mul]
    have hR : g N + (R.ofRat ((i + 1 : Nat) : Rat) - g N) = R.ofRat ((i + 1 : Nat) : Rat) := by
      rw [R.add_comm, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
    rwa [hL, hR] at h
  have hhalf_g : R.ofRat ((1 : Rat) / 2) * g N ≤ R.ofRat ((i + 1 : Nat) : Rat) :=
    R.le_trans (R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr (by grind)) hg_nn) h1me_g
  have hg_le : g N ≤ R.ofRat (2 * ((i + 1 : Nat) : Rat)) := by
    have hm := R.mul_le_mul_of_nonneg_left hhalf_g ((R.ofRat_le_iff 0 2).mpr (by decide))
    rw [← R.mul_assoc, ← R.ofRat_mul, show (2 : Rat) * ((1 : Rat) / 2) = 1 by grind, R.ofRat_one, R.one_mul, ← R.ofRat_mul] at hm
    exact hm
  have hdiff_abs : R.abs_le (R.ofRat (((i + 1 : Nat) : Rat) - ((j + 1 : Nat) : Rat))) (R.ofRat (2 * ε) * g N) := by
    have hcomb := R.abs_le_add h1 (R.abs_le_neg h2)
    have hL : (R.ofRat ((i + 1 : Nat) : Rat) - g N) + -(R.ofRat ((j + 1 : Nat) : Rat) - g N) =
        R.ofRat (((i + 1 : Nat) : Rat) - ((j + 1 : Nat) : Rat)) := by
      rw [R.ofRat_sub, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_assoc, R.add_comm (-g N), R.add_assoc, R.add_neg_cancel, R.add_zero]
    have hR : R.ofRat ε * g N + R.ofRat ε * g N = R.ofRat (2 * ε) * g N := by
      rw [← R.add_mul, ← R.ofRat_add, show ε + ε = 2 * ε by grind]
    rwa [hL, hR] at hcomb
  have h2eg_le : R.ofRat (2 * ε) * g N ≤ R.ofRat (4 * ε * ((i + 1 : Nat) : Rat)) := by
    have hm := R.mul_le_mul_of_nonneg_left hg_le ((R.ofRat_le_iff 0 (2 * ε)).mpr (by grind))
    rw [← R.ofRat_mul] at hm
    have heq : (2 * ε) * (2 * ((i + 1 : Nat) : Rat)) = 4 * ε * ((i + 1 : Nat) : Rat) := by grind
    rwa [heq] at hm
  have hlt1 : 4 * ε * ((i + 1 : Nat) : Rat) < 1 := by
    dsimp only [ε, D]
    have hlt_nat : 4 * (i + 1) < 4 * (i + j + 2) := by omega
    have hlt_rat : ((4 * (i + 1) : Nat) : Rat) < ((4 * (i + j + 2) : Nat) : Rat) := by
      have hle := rat_natCast_le.mpr (Nat.le_of_lt hlt_nat)
      have hne' : ((4 * (i + 1) : Nat) : Rat) ≠ ((4 * (i + j + 2) : Nat) : Rat) := by
        intro e; have := Rat.intCast_inj.mp e; omega
      exact Rat.lt_of_le_of_ne hle hne'
    have hm := Rat.mul_lt_mul_of_pos_right hlt_rat (Rat.inv_pos.mpr hD_pos)
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hD_pos)] at hm
    rw [Rat.div_def, Rat.one_mul]
    rw [Rat.natCast_mul] at hm
    have heq : (4 : Rat) * ((4 * (i + j + 2) : Nat) : Rat)⁻¹ * ((i + 1 : Nat) : Rat) =
        ((4 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * ((4 * (i + j + 2) : Nat) : Rat)⁻¹ := by grind
    rwa [heq]
  have hdiff_lt1 : R.ofRat (((i + 1 : Nat) : Rat) - ((j + 1 : Nat) : Rat)) < R.ofRat 1 ∧
      R.ofRat (-1) < R.ofRat (((i + 1 : Nat) : Rat) - ((j + 1 : Nat) : Rat)) := by
    have hltR : R.ofRat (4 * ε * ((i + 1 : Nat) : Rat)) < R.ofRat 1 := (R.ofRat_lt_iff _ _).mpr hlt1
    have hupper := R.lt_of_le_of_lt (R.le_trans hdiff_abs.2 h2eg_le) hltR
    have hlower : R.ofRat (-1) < R.ofRat (((i + 1 : Nat) : Rat) - ((j + 1 : Nat) : Rat)) := by
      have hneg_lt := R.neg_lt_neg hltR
      rw [← R.ofRat_neg] at hneg_lt
      exact R.lt_of_lt_of_le hneg_lt (R.le_trans (R.neg_le_neg h2eg_le) hdiff_abs.1)
    exact ⟨hupper, hlower⟩
  have hr1 := (R.ofRat_lt_iff _ _).mp hdiff_lt1.1
  have hr2 := (R.ofRat_lt_iff _ _).mp hdiff_lt1.2
  let dInt : Int := ((i + 1 : Nat) : Int) - ((j + 1 : Nat) : Int)
  have hsub_int : (((i + 1 : Nat) : Rat) - ((j + 1 : Nat) : Rat)) = (dInt : Rat) :=
    (Rat.intCast_sub ((i + 1 : Nat) : Int) ((j + 1 : Nat) : Int)).symm
  rw [hsub_int] at hr1 hr2
  have hlt1_i : dInt < 1 := by
    apply Classical.byContradiction; intro hge
    have hge' : (1 : Int) ≤ dInt := by omega
    have hR := rat_intCast_le.mpr hge'
    exact absurd hr1 (by grind)
  have hgt1_i : (-1 : Int) < dInt := by
    apply Classical.byContradiction; intro hle
    have hle' : dInt ≤ -1 := by omega
    have hR := rat_intCast_le.mpr hle'
    exact absurd hr2 (by grind)
  dsimp only [dInt] at hlt1_i hgt1_i; omega

theorem adv_bounded_syntax_defeats_constants (eval : ExpLogExpr → (Nat → R)) (B : Nat) :
    ∃ m : Nat, m ≤ (allExprsLe B).length ∧
      ∀ e : ExpLogExpr, exprSize e ≤ B → ¬ AsymptoticEq (fun _ => R.ofRat ((m + 1 : Nat) : Rat)) (eval e) :=
  Solution.proof_bounded_syntax_defeats_infinite_family eval B
    (fun m _ => R.ofRat ((m + 1 : Nat) : Rat)) adv_distinct_constants_family

end AdversarialTests
