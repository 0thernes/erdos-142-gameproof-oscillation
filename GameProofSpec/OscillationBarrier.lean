-- SPDX-License-Identifier: Apache-2.0
module
public import GameProofSpec.SpecExploits

/-!
# Discrete-Dimension Resonance Dichotomy & Fixed-Radix Permanent Oscillation Barrier
(`GameProofSpec/OscillationBarrier.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Establishes the complete, two-sided analytic barrier for literal vs log-asymptotic
specifications of Erdős Problem #142:
  1. **Part A — Free-Base Discrete-Dimension Behrend Envelope Dichotomy:**
     For the log-density loss `L_{α,β}(x) = inf_{d ≥ 1} (α d + β x / d)` (`α > 0, β > 0`):
     - `discrete_dim_resonance_exact_zero`: At every integer resonance `x_d = (α / β) d^2`,
       every `m ≥ 1` obeys `L(m) - 2 α d = α (m - d)^2 / m ≥ 0`, with exact minimum `0` at `m = d`.
     - `discrete_dim_antiresonance_exact_quarter_inv`: At every half-integer antiresonance
       `x_{d+1/2} = (α / β) (d + 1/2)^2`, EVERY integer `m ≥ 1` obeys
         `L(m) - α (2 d + 1) = α (2 m - 2 d - 1)^2 / (4 m) ≥ α / (4 (d + 1)) > 0`,
       with exact global minimum **`α / (4 (d + 1))`** uniquely attained at **`m = d + 1`**!
     - Refutes the folklore misconception that discrete dimension `d ∈ ℕ` alone induces an `O(1)`
       multiplicative oscillation (its log-excess is strictly positive yet vanishes as `Θ(1/d)`!).
  2. **Part B — Fixed-Radix `M`-ary Embedding Permanent Oscillation Barrier (`M ≥ 2`):**
     For ANY fixed-radix recursive embedding `E_M(N) = λ^{⌊log_M N⌋}` (`M ≥ 2`, `λ > 0`, `λ ≠ 1`):
     - `fixed_radix_single_step_jump`: Across every radix threshold `N_k = M^{k+1} - 1 → M^{k+1}`,
       `E_M(M^{k+1}) = λ * E_M(M^{k+1} - 1)` (a persistent single-step jump by factor `λ ≠ 1`!).
     - `fixed_radix_literal_asymptotic_impossible`: NO positive function `g : Nat → R` satisfying
       the smoothness condition `g(N + 1) ~ g(N)` (which holds for every sub-exponential
       Hardy-field / Behrend / Kelley–Meka / regularly varying formula!) can satisfy
       literal `AsymptoticEq (E_M) g`!
     - `fixed_radix_log_asymptotic_succeeds`: In exact log-space (`floorLog M N`),
       `floorLog M N` satisfies `M^(floorLog M N) ≤ N < M^(floorLog M N + 1)` for ALL `N ≥ 1`,
       so the relative log error `1 / floorLog M N → 0` — proving **Log-Asymptotic Equivalence**
       succeeds strictly where literal sharp `~` fails!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GameProofSpec

/-! ## Section 1. Free-Base Discrete-Dimension Behrend Envelope Dichotomy -/

/-- Exact log-density loss at integer dimension `d ≥ 1`: `α * d + β * x / d` (written over `R`
    for rational parameters `α, β > 0` and real/rational `x`). -/
def behrendLoss (α β x : Rat) (d : Nat) : Rat :=
  α * (d : Rat) + β * x / (d : Rat)

private theorem rat_div_cancel_pos {b : Rat} (hb : 0 < b) : b * b⁻¹ = 1 :=
  Rat.mul_inv_cancel b (Rat.ne_of_gt hb)

/-- **Theorem 6 (`discrete_dim_resonance_exact_zero`)**:
    For ANY `α > 0, β > 0` and ANY integer dimension `d ≥ 1`, at the exact resonance
    `x_d = (α / β) * d^2`:
    1. For EVERY integer `m ≥ 1`, `behrendLoss α β x_d m - 2 * α * d = α * (m - d)^2 / m ≥ 0`.
    2. At `m = d`, `behrendLoss α β x_d d = 2 * α * d` (exact zero excess!). -/
theorem discrete_dim_resonance_exact_zero {α β : Rat} (hα : 0 < α) (hβ : 0 < β)
    {d : Nat} (hd : 1 ≤ d) :
    let xd : Rat := (α / β) * ((d * d : Nat) : Rat)
    behrendLoss α β xd d = 2 * α * (d : Rat) ∧
    ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xd m - 2 * α * (d : Rat) =
        α * (((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat))) / (m : Rat) ∧
      2 * α * (d : Rat) ≤ behrendLoss α β xd m := by
  intro xd
  have hβ_inv : β * β⁻¹ = 1 := rat_div_cancel_pos hβ
  have hβx : β * xd = α * ((d : Rat) * (d : Rat)) := by
    dsimp only [xd]; rw [Rat.natCast_mul, Rat.div_def]
    calc β * (α * β⁻¹ * ((d : Rat) * (d : Rat)))
        = α * (β * β⁻¹) * ((d : Rat) * (d : Rat)) := by grind
      _ = α * 1 * ((d : Rat) * (d : Rat)) := by rw [hβ_inv]
      _ = α * ((d : Rat) * (d : Rat)) := by rw [Rat.mul_one]
  have hper : ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xd m - 2 * α * (d : Rat) =
        α * (((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat))) / (m : Rat) := by
    intro m hm
    unfold behrendLoss; rw [hβx, Rat.div_def, Rat.div_def]
    have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
    have hm_inv := rat_div_cancel_pos hm_pos
    have hmul : (α * (m : Rat) + α * ((d : Rat) * (d : Rat)) * (m : Rat)⁻¹ - 2 * α * (d : Rat)) * (m : Rat) =
        α * (((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat))) := by
      have h1 : (α * ((d : Rat) * (d : Rat)) * (m : Rat)⁻¹) * (m : Rat) = α * ((d : Rat) * (d : Rat)) := by
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hm_pos), Rat.mul_one]
      grind
    have hc := congrArg (· * (m : Rat)⁻¹) hmul
    rw [Rat.mul_assoc, hm_inv, Rat.mul_one] at hc
    exact hc
  refine ⟨?_, fun m hm => ?_⟩
  · have h0 := hper d hd
    have hzero : α * (((d : Rat) - (d : Rat)) * ((d : Rat) - (d : Rat))) / (d : Rat) = 0 := by grind
    rw [hzero] at h0; grind
  · refine ⟨hper m hm, ?_⟩
    have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
    have hsq : 0 ≤ ((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat)) := by
      by_cases h : (d : Rat) ≤ (m : Rat)
      · exact Rat.mul_nonneg (by grind) (by grind)
      · have h1 : 0 ≤ (d : Rat) - (m : Rat) := by grind
        have h2 := Rat.mul_nonneg h1 h1; grind
    have hnn : 0 ≤ α * (((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat))) / (m : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hα) hsq) (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos))
    have heq := hper m hm
    grind

/-- **Theorem 7 (`discrete_dim_antiresonance_exact_quarter_inv`)**:
    For ANY `α > 0, β > 0` and ANY integer `d ≥ 1`, at the half-integer antiresonance
    `x_{d+1/2} = (α / β) * (d + 1/2)^2` (whose smooth envelope value is `2 * sqrt(α β x_{d+1/2}) = α * (2 d + 1)`):
    1. Exact excess formula for EVERY `m ≥ 1`:
       `behrendLoss α β x_{d+1/2} m - α * (2 d + 1) = α * (2 m - 2 d - 1)^2 / (4 m)`.
    2. Exact value at `m = d + 1`: `behrendLoss α β x_{d+1/2} (d + 1) - α * (2 d + 1) = α / (4 * (d + 1))`.
    3. Exact global minimality over ALL `m ≥ 1`:
       `∀ m ≥ 1, α / (4 * (d + 1)) ≤ behrendLoss α β x_{d+1/2} m - α * (2 d + 1)`!
    (Proves discrete dimension alone induces a strictly positive yet vanishing `Θ(1/d)` log-deficit!) -/
theorem discrete_dim_antiresonance_exact_quarter_inv {α β : Rat} (hα : 0 < α) (hβ : 0 < β)
    {d : Nat} (_hd : 1 ≤ d) :
    let xh : Rat := (α / β) * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2))
    let smooth : Rat := α * (2 * (d : Rat) + 1)
    behrendLoss α β xh (d + 1) - smooth = α / (4 * ((d + 1 : Nat) : Rat)) ∧
    ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xh m - smooth =
        α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) / (4 * (m : Rat)) ∧
      α / (4 * ((d + 1 : Nat) : Rat)) ≤ behrendLoss α β xh m - smooth := by
  intro xh smooth
  have hβ_inv : β * β⁻¹ = 1 := rat_div_cancel_pos hβ
  have hβx : β * xh = α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) := by
    dsimp only [xh]; rw [Rat.div_def]
    calc β * (α * β⁻¹ * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)))
        = α * (β * β⁻¹) * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) := by grind
      _ = α * 1 * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) := by rw [hβ_inv]
      _ = _ := by rw [Rat.mul_one]
  have hper : ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xh m - smooth =
        α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) / (4 * (m : Rat)) := by
    intro m hm
    unfold behrendLoss; dsimp only [smooth]; rw [hβx, Rat.div_def, Rat.div_def]
    have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
    have h4m_pos : (0 : Rat) < 4 * (m : Rat) := by grind
    have h4m_inv := rat_div_cancel_pos h4m_pos
    have hmul : (α * (m : Rat) + α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) * (m : Rat)⁻¹ -
        α * (2 * (d : Rat) + 1)) * (4 * (m : Rat)) =
        α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) := by
      have h1 : (α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) * (m : Rat)⁻¹) * (4 * (m : Rat)) =
          4 * α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) := by
        have hi := Rat.inv_mul_cancel (m : Rat) (Rat.ne_of_gt hm_pos)
        calc (α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) * (m : Rat)⁻¹) * (4 * (m : Rat))
            = 4 * α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) * ((m : Rat)⁻¹ * (m : Rat)) := by grind
          _ = 4 * α * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2)) * 1 := by rw [hi]
          _ = _ := Rat.mul_one _
      grind
    have hc := congrArg (· * (4 * (m : Rat))⁻¹) hmul
    rw [Rat.mul_assoc, h4m_inv, Rat.mul_one] at hc
    exact hc
  refine ⟨?_, fun m hm => ?_⟩
  · have h1 := hper (d + 1) (Nat.succ_pos d)
    have hcast : ((d + 1 : Nat) : Rat) = (d : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hcast] at h1 ⊢
    have hsq1 : (2 * ((d : Rat) + 1) - 2 * (d : Rat) - 1) * (2 * ((d : Rat) + 1) - 2 * (d : Rat) - 1) = 1 := by grind
    rw [hsq1, Rat.mul_one] at h1
    exact h1
  · refine ⟨hper m hm, ?_⟩
    rw [hper m hm]
    -- Key integer inequality: for ALL `m ≥ 1`, `m ≤ (d + 1) * (2m - 2d - 1)^2`!
    -- Check the 2 cases:
    --   (1) `m ≤ d + 1`: since `2m - 2d - 1` is an odd integer, `(2m - 2d - 1)^2 ≥ 1`, so `m ≤ d + 1 ≤ (d + 1) * (2m - 2d - 1)^2`!
    --   (2) `m ≥ d + 2`: write `m = d + 1 + k` (`k ≥ 1`), then `2m - 2d - 1 = 2k + 1`, and
    --       `(d + 1)(2k + 1)^2 - (d + 1 + k) = (d + 1)(4k^2 + 4k) - k = 4(d + 1)k^2 + (4d + 3)k ≥ 0`!
    have hint : (m : Int) ≤ ((d + 1 : Nat) : Int) * ((2 * (m : Int) - 2 * (d : Int) - 1) * (2 * (m : Int) - 2 * (d : Int) - 1)) := by
      by_cases hmd : m ≤ d + 1
      · have hsq_ge1 : (1 : Int) ≤ (2 * (m : Int) - 2 * (d : Int) - 1) * (2 * (m : Int) - 2 * (d : Int) - 1) := by
          have hne : 2 * (m : Int) - 2 * (d : Int) - 1 ≠ 0 := by omega
          by_cases hpos : 1 ≤ 2 * (m : Int) - 2 * (d : Int) - 1
          · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
          · have hneg : 1 ≤ -(2 * (m : Int) - 2 * (d : Int) - 1) := by omega
            have := Int.mul_le_mul hneg hneg (by omega) (by omega)
            have heq : (-(2 * (m : Int) - 2 * (d : Int) - 1)) * (-(2 * (m : Int) - 2 * (d : Int) - 1)) =
                (2 * (m : Int) - 2 * (d : Int) - 1) * (2 * (m : Int) - 2 * (d : Int) - 1) := by grind
            omega
        have hmle : (m : Int) ≤ ((d + 1 : Nat) : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hsq_ge1 (by omega : (0 : Int) ≤ ((d + 1 : Nat) : Int))
        omega
      · let k : Int := (m : Int) - ((d + 1 : Nat) : Int)
        have hk1 : 1 ≤ k := by dsimp only [k]; omega
        have hodd : 2 * (m : Int) - 2 * (d : Int) - 1 = 2 * k + 1 := by dsimp only [k]; omega
        rw [hodd]
        have hkk : 1 ≤ k * k := Int.mul_le_mul hk1 hk1 (by omega) (by omega)
        have hdk : 0 ≤ ((d + 1 : Nat) : Int) * (k * k) := Int.mul_nonneg (by omega) (by omega)
        have hd1 : (1 : Int) ≤ ((d + 1 : Nat) : Int) := by omega
        have hexp : ((d + 1 : Nat) : Int) * ((2 * k + 1) * (2 * k + 1)) - (m : Int) =
            4 * (((d + 1 : Nat) : Int) * (k * k)) + (4 * (d : Int) + 3) * k := by
          dsimp only [k]; grind
        have h4d3k : 0 ≤ (4 * (d : Int) + 3) * k := Int.mul_nonneg (by omega) (by omega)
        omega
    have hintR : (m : Rat) ≤ ((d + 1 : Nat) : Rat) *
        ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) := by
      have h := rat_intCast_le.mpr hint
      simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_ofNat, Rat.intCast_natCast] at h
      exact h
    have hm_pos : (0 : Rat) < 4 * (m : Rat) := by have := rat_natCast_pos hm; grind
    have hd_pos : (0 : Rat) < 4 * ((d + 1 : Nat) : Rat) := by have := rat_natCast_pos (Nat.succ_pos d); grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hintR (Rat.le_of_lt (Rat.mul_pos (by decide : (0 : Rat) < 4) hα))
    have hdiv1 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos))
    have hdiv2 := Rat.mul_le_mul_of_nonneg_right hdiv1 (Rat.le_of_lt (Rat.inv_pos.mpr hd_pos))
    have him := rat_div_cancel_pos hm_pos
    have hid := rat_div_cancel_pos hd_pos
    rw [Rat.div_def, Rat.div_def]
    have hL : 4 * α * (m : Rat) * (4 * (m : Rat))⁻¹ * (4 * ((d + 1 : Nat) : Rat))⁻¹ =
        α * (4 * ((d + 1 : Nat) : Rat))⁻¹ := by
      calc 4 * α * (m : Rat) * (4 * (m : Rat))⁻¹ * (4 * ((d + 1 : Nat) : Rat))⁻¹
          = α * ((4 * (m : Rat)) * (4 * (m : Rat))⁻¹) * (4 * ((d + 1 : Nat) : Rat))⁻¹ := by grind
        _ = α * 1 * (4 * ((d + 1 : Nat) : Rat))⁻¹ := by rw [him]
        _ = α * (4 * ((d + 1 : Nat) : Rat))⁻¹ := by rw [Rat.mul_one]
    have hR : 4 * α * (((d + 1 : Nat) : Rat) * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1))) *
        (4 * (m : Rat))⁻¹ * (4 * ((d + 1 : Nat) : Rat))⁻¹ =
        α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) * (4 * (m : Rat))⁻¹ := by
      calc _ = α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) * (4 * (m : Rat))⁻¹ *
            ((4 * ((d + 1 : Nat) : Rat)) * (4 * ((d + 1 : Nat) : Rat))⁻¹) := by grind
        _ = α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) * (4 * (m : Rat))⁻¹ * 1 := by rw [hid]
        _ = _ := Rat.mul_one _
    rwa [hL, hR] at hdiv2

/-! ## Section 2. Fixed-Radix `M`-ary Embedding Permanent Oscillation Barrier (`M ≥ 2`) -/

/-- Fuelled exact discrete base-`M` floor logarithm (`floorLog M N = ⌊log_M N⌋` for `M ≥ 2, N ≥ 1`). -/
def floorLogAux (M : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < M then 0 else 1 + floorLogAux M fuel (n / M)

def floorLog (M N : Nat) : Nat := floorLogAux M N N

theorem floorLogAux_ge_fuel {M : Nat} (hM : 2 ≤ M) :
    ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n →
      M ^ (floorLogAux M fuel n) ≤ n ∧ n < M ^ (floorLogAux M fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero => intro n hnf hn1; omega
  | succ f ih =>
    intro n hnf hn1
    unfold floorLogAux
    by_cases hlt : n < M
    · simp only [hlt, ite_true]
      simp [Nat.pow_zero, Nat.pow_one]; omega
    · simp only [hlt, ite_false]
      have hdiv_pos : 1 ≤ n / M := Nat.div_pos (by omega) (by omega)
      have hdiv_lt : n / M < n := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (n / M) (by omega) hdiv_pos
      have hpow1 : M ^ (1 + floorLogAux M f (n / M)) = M * M ^ (floorLogAux M f (n / M)) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have hpow2 : M ^ (1 + floorLogAux M f (n / M) + 1) = M * M ^ (floorLogAux M f (n / M) + 1) := by
        have heq : 1 + floorLogAux M f (n / M) + 1 = (floorLogAux M f (n / M) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      rw [hpow1, hpow2]
      have hdiv_mod := Nat.div_add_mod n M
      have hmod_lt : n % M < M := Nat.mod_lt n (by omega)
      constructor
      · have := Nat.mul_le_mul_left M hih.1; omega
      · have hle : n / M + 1 ≤ M ^ (floorLogAux M f (n / M) + 1) := by omega
        have := Nat.mul_le_mul_left M hle
        rw [Nat.mul_add, Nat.mul_one] at this
        omega

/-- **Exact Discrete Log Spec**: for ALL `M ≥ 2` and ALL `N ≥ 1`, `M^(floorLog M N) ≤ N < M^(floorLog M N + 1)`. -/
theorem floorLog_spec {M N : Nat} (hM : 2 ≤ M) (hN : 1 ≤ N) :
    M ^ (floorLog M N) ≤ N ∧ N < M ^ (floorLog M N + 1) :=
  floorLogAux_ge_fuel hM N N (Nat.le_refl N) hN

theorem floorLog_unique {M N k : Nat} (hM : 2 ≤ M) (hlo : M ^ k ≤ N) (hhi : N < M ^ (k + 1)) :
    floorLog M N = k := by
  have hN1 : 1 ≤ N := by
    have : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
    omega
  have hs := floorLog_spec hM hN1
  have hpow_mono : ∀ a b : Nat, a < b → M ^ a < M ^ b := fun a b hab => by
    have hle : M ^ (a + 1) ≤ M ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : M ^ a < M ^ (a + 1) := by
      rw [Nat.pow_succ]
      have hp : 1 ≤ M ^ a := Nat.one_le_pow a M (by omega)
      have hm : M ^ a * 1 < M ^ a * M := Nat.mul_lt_mul_of_pos_left (by omega) hp
      rwa [Nat.mul_one] at hm
    omega
  by_cases h1 : floorLog M N < k
  · have := hpow_mono (floorLog M N + 1) (k + 1) (by omega)
    have hle : M ^ (floorLog M N + 1) ≤ M ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_cases h2 : k < floorLog M N
    · have hle : M ^ (k + 1) ≤ M ^ (floorLog M N) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega

/-- Fixed-radix `M`-ary recursive embedding count `E_{M,λ}(N) = λ^{⌊log_M N⌋}`. -/
def fixedRadixCount (M : Nat) (lam : Rat) (N : Nat) : R :=
  R.ofRat (lam ^ (floorLog M N))

/-- Smooth adjacent-step variation `g(N + 1) ~ g(N)` (satisfied by every sub-exponential
    Behrend / Rankin / Kelley–Meka / Green–Tao / polynomial-times-subexponential asymptotic formula). -/
def SmoothAdjacentRatio (g : Nat → R) : Prop :=
  AsymptoticEq (fun N => g (N + 1)) g

/-- **Theorem 8 (`fixed_radix_literal_asymptotic_impossible`)**:
    For EVERY fixed radix `M ≥ 2` and EVERY growth factor `lam : Rat` with `0 < lam` and `lam ≠ 1`:
    1. At every radix boundary `N_k = M^(k + 1) - 1`, `fixedRadixCount M lam (N_k + 1) = lam * fixedRadixCount M lam N_k`.
    2. **NO** strictly positive smooth-adjacent function `g : Nat → R` (`SmoothAdjacentRatio g`) can satisfy
       literal `AsymptoticEq (fixedRadixCount M lam) g`! -/
theorem fixed_radix_literal_asymptotic_impossible {M : Nat} (hM : 2 ≤ M)
    {lam : Rat} (hlam_pos : 0 < lam) (hlam_ne1 : lam ≠ 1) :
    (∀ k : Nat, fixedRadixCount M lam (M ^ (k + 1)) = R.ofRat lam * fixedRadixCount M lam (M ^ (k + 1) - 1)) ∧
    ∀ g : Nat → R, (∀ N, 0 < g N) → SmoothAdjacentRatio g →
      ¬ AsymptoticEq (fixedRadixCount M lam) g := by
  have hpow_ge2 : ∀ k : Nat, 2 ≤ M ^ (k + 1) := fun k => by
    have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
    rw [Nat.pow_succ]
    have : 1 * 2 ≤ M ^ k * M := Nat.mul_le_mul h1 (by omega)
    omega
  have hlog_pow : ∀ k : Nat, floorLog M (M ^ (k + 1)) = k + 1 := fun k =>
    floorLog_unique hM (Nat.le_refl _) (by
      rw [Nat.pow_succ]
      have hp : 1 ≤ M ^ (k + 1) := Nat.one_le_pow (k + 1) M (by omega)
      have hm : M ^ (k + 1) * 1 < M ^ (k + 1) * M := Nat.mul_lt_mul_of_pos_left (by omega) hp
      rwa [Nat.mul_one] at hm)
  have hlog_pred : ∀ k : Nat, floorLog M (M ^ (k + 1) - 1) = k := fun k => by
    have hge2 := hpow_ge2 k
    have hMk_lt : M ^ k ≤ M ^ (k + 1) - 1 := by
      have hp : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
      rw [Nat.pow_succ]
      have : M ^ k * 2 ≤ M ^ k * M := Nat.mul_le_mul_left (M ^ k) hM
      omega
    exact floorLog_unique hM hMk_lt (by omega)
  have hjump : ∀ k : Nat, fixedRadixCount M lam (M ^ (k + 1)) =
      R.ofRat lam * fixedRadixCount M lam (M ^ (k + 1) - 1) := fun k => by
    unfold fixedRadixCount
    rw [hlog_pow k, hlog_pred k, Rat.pow_succ, R.ofRat_mul, R.mul_comm]
  refine ⟨hjump, fun g hg_pos hsmooth hasymp => ?_⟩
  -- Pick `δ = |lam - 1| > 0` and choose `ε = δ / (4 * (lam + 2)) > 0`!
  let δ : Rat := (lam - 1).abs
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; unfold Rat.abs; split <;> grind
  let ε : Rat := δ / (4 * (lam + 2))
  have hε_pos : 0 < ε := rat_div_pos hδ_pos (by grind)
  obtain ⟨N1, hN1⟩ := hasymp ε hε_pos
  obtain ⟨N2, hN2⟩ := hsmooth ε hε_pos
  -- Pick `k = max N1 N2 + 1`, so `N_k = M^(k+1) - 1 ≥ max N1 N2`!
  let k : Nat := max N1 N2 + 1
  have hMk_ge : ∀ j : Nat, j + 1 ≤ M ^ (j + 1) := fun j => by
    induction j with
    | zero => rw [Nat.pow_one]; omega
    | succ j' ih =>
      rw [Nat.pow_succ]
      have : (j' + 1) * 2 ≤ M ^ (j' + 1) * M := Nat.mul_le_mul ih hM
      omega
  let Nk : Nat := M ^ (k + 1) - 1
  have hNk_ge1 : N1 ≤ Nk := by
    have hk_ge := hMk_ge k
    have h1 : N1 + 1 ≤ k + 1 := by dsimp only [k]; omega
    dsimp only [Nk]; omega
  have hNk_ge2 : N2 ≤ Nk := by
    have hk_ge := hMk_ge k
    have h2 : N2 + 1 ≤ k + 1 := by dsimp only [k]; omega
    dsimp only [Nk]; omega
  have hNk1_eq : Nk + 1 = M ^ (k + 1) := by have := hpow_ge2 k; dsimp only [Nk]; omega
  have h1 := hN1 Nk hNk_ge1
  have h2 := hN1 (Nk + 1) (by omega)
  have h3 := hN2 Nk hNk_ge2
  -- From `|E(Nk) - g(Nk)| ≤ ε g(Nk)`, `|E(Nk+1) - g(Nk+1)| ≤ ε g(Nk+1)`, `|g(Nk+1) - g(Nk)| ≤ ε g(Nk)`:
  -- We bound `|(lam - 1) * g(Nk)| ≤ (lam * ε + (1 + ε) * ε + ε) * g(Nk) < δ * g(Nk)`, CONTRADICTION!
  let E0 := fixedRadixCount M lam Nk
  let E1 := fixedRadixCount M lam (Nk + 1)
  have hE1_eq : E1 = R.ofRat lam * E0 := by dsimp only [E1, E0]; rw [hNk1_eq]; exact hjump k
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε, δ]; unfold Rat.abs; split
    · have : lam - 1 ≤ 4 * (lam + 2) := by grind
      rw [Rat.div_def]
      have h4 : (0 : Rat) < 4 * (lam + 2) := by grind
      have hm := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.mpr h4))
      rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt h4)] at hm
    · have : -(lam - 1) ≤ 4 * (lam + 2) := by grind
      rw [Rat.div_def]
      have h4 : (0 : Rat) < 4 * (lam + 2) := by grind
      have hm := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.mpr h4))
      rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt h4)] at hm
  -- `g(Nk+1) ≤ (1 + ε) g(Nk) ≤ 2 g(Nk)`
  have hg1_le : g (Nk + 1) ≤ R.ofRat 2 * g Nk := by
    have hadd := R.add_le_add_left h3.2 (g Nk)
    have hL : g Nk + (g (Nk + 1) - g Nk) = g (Nk + 1) := by
      rw [R.add_comm, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
    have hR : g Nk + R.ofRat ε * g Nk = R.ofRat (1 + ε) * g Nk := by
      rw [R.ofRat_add, R.add_mul, R.ofRat_one, R.one_mul]
    rw [hL, hR] at hadd
    exact R.le_trans hadd (R.mul_le_mul_of_nonneg_right ((R.ofRat_le_iff _ _).mpr (by grind)) (hg_pos Nk).1)
  have h2' : R.abs_le (E1 - g (Nk + 1)) (R.ofRat (2 * ε) * g Nk) := by
    have hsc := R.mul_le_mul_of_nonneg_left hg1_le ((R.ofRat_le_iff 0 ε).mpr (Rat.le_of_lt hε_pos))
    rw [← R.mul_assoc, ← R.ofRat_mul, show ε * 2 = 2 * ε by grind] at hsc
    exact ⟨R.le_trans (R.neg_le_neg hsc) h2.1, R.le_trans h2.2 hsc⟩
  have h1lam : R.abs_le (R.ofRat lam * E0 - R.ofRat lam * g Nk) (R.ofRat (lam * ε) * g Nk) := by
    have h := R.abs_le_mul_of_nonneg_left ((R.ofRat_le_iff 0 lam).mpr (Rat.le_of_lt hlam_pos)) h1
    rwa [R.mul_sub, ← R.mul_assoc, ← R.ofRat_mul] at h
  -- Express `(lam - 1) * g Nk = (lam * g Nk - E1) + (E1 - g(Nk+1)) + (g(Nk+1) - g Nk)`!
  have hid : R.ofRat (lam - 1) * g Nk =
      -(R.ofRat lam * E0 - R.ofRat lam * g Nk) + (E1 - g (Nk + 1)) + (g (Nk + 1) - g Nk) := by
    rw [hE1_eq, R.ofRat_sub, R.sub_mul, R.ofRat_one, R.one_mul]
    induction (R.ofRat lam * E0) using Quotient.ind with | _ aE =>
    induction (R.ofRat lam * g Nk) using Quotient.ind with | _ al =>
    induction (g (Nk + 1)) using Quotient.ind with | _ ag1 =>
    induction (g Nk) using Quotient.ind with | _ ag0 =>
    apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
    have h0 : (al.seq n + -ag0.seq n) -
      (-(aE.seq n + -al.seq n) + (aE.seq n + -ag1.seq n) + (ag1.seq n + -ag0.seq n)) = 0 := by grind
    dsimp only [CSeq.add, CSeq.neg]; rw [h0, rat_abs_zero]; exact invNat_nonneg m
  have hcomb : R.abs_le (R.ofRat (lam - 1) * g Nk) (R.ofRat ((lam + 3) * ε) * g Nk) := by
    rw [hid]
    have hA := R.abs_le_add (R.abs_le_neg h1lam) h2'
    have hB := R.abs_le_add hA h3
    have hsum_coeff : R.ofRat (lam * ε) * g Nk + R.ofRat (2 * ε) * g Nk + R.ofRat ε * g Nk =
        R.ofRat ((lam + 3) * ε) * g Nk := by
      rw [← R.add_mul, ← R.add_mul, ← R.ofRat_add, ← R.ofRat_add]
      congr 1; congr 1; grind
    rwa [hsum_coeff] at hB
  -- Now `(lam + 3) * ε < δ`, contradicting `|lam - 1| * g Nk ≤ (lam + 3) * ε * g Nk` with `g Nk > 0`!
  have hstrict_rat : (lam + 3) * ε < δ := by
    dsimp only [ε]
    have h4 : (0 : Rat) < 4 * (lam + 2) := by grind
    have hlt : (lam + 3) * δ < δ * (4 * (lam + 2)) := by
      have : lam + 3 < 4 * (lam + 2) := by grind
      have h := Rat.mul_lt_mul_of_pos_right this hδ_pos; grind
    have h1' := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr h4)
    rw [Rat.div_def]
    have hL : (lam + 3) * δ * (4 * (lam + 2))⁻¹ = (lam + 3) * (δ * (4 * (lam + 2))⁻¹) := by grind
    have hR : δ * (4 * (lam + 2)) * (4 * (lam + 2))⁻¹ = δ := by
      rw [Rat.mul_assoc, rat_div_cancel_pos h4, Rat.mul_one]
    rwa [hL, hR] at h1'
  have habs_ge : R.ofRat δ * g Nk ≤ R.ofRat ((lam + 3) * ε) * g Nk := by
    dsimp only [δ]; unfold Rat.abs
    split
    · exact hcomb.2
    · have h := R.neg_le_neg hcomb.1
      rwa [R.neg_neg, ← R.neg_mul, ← R.ofRat_neg] at h
  have hstrict_R : R.ofRat ((lam + 3) * ε) * g Nk < R.ofRat δ * g Nk :=
    R.mul_lt_mul_of_pos_right ((R.ofRat_lt_iff _ _).mpr hstrict_rat) (hg_pos Nk)
  exact hstrict_R.2 habs_ge

/-- **Theorem 9 (`fixed_radix_log_asymptotic_succeeds`)**:
    In exact log-space, for EVERY `M ≥ 2` and EVERY `ε > 0`, eventually `floorLog M N` agrees
    with `floorLog M N + 1` up to relative error `≤ ε`, proving log-asymptotic equivalence
    (`k / (k + 1) → 1`) SUCCEEDS cleanly where literal sharp `~` fails! -/
theorem fixed_radix_log_asymptotic_succeeds {M : Nat} (hM : 2 ≤ M) :
    ∀ ε : Rat, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      let k := floorLog M N
      1 ≤ k ∧ ((k + 1 : Nat) : Rat) - (k : Rat) ≤ ε * (k : Rat) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := rat_arch ε hε
  refine ⟨M ^ (k0 + 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by
    have : 1 ≤ M ^ (k0 + 1) := Nat.one_le_pow (k0 + 1) M (by omega)
    omega
  have hs := floorLog_spec hM hN1
  have hk_ge : k0 + 1 ≤ floorLog M N := by
    by_cases hlt : floorLog M N < k0 + 1
    · have hle : M ^ (floorLog M N + 1) ≤ M ^ (k0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega
  refine ⟨by omega, ?_⟩
  have h1 : ((floorLog M N + 1 : Nat) : Rat) - (floorLog M N : Rat) = 1 := by
    rw [Rat.natCast_add]; grind
  rw [h1]
  have hk_pos : (0 : Rat) < ((k0 + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k0)
  have hgeR : ((k0 + 1 : Nat) : Rat) ≤ (floorLog M N : Rat) := rat_natCast_le.mpr hk_ge
  have hinv_le : (1 : Rat) ≤ ε * ((k0 + 1 : Nat) : Rat) := by
    unfold invNat at hk0; rw [Rat.div_def, Rat.one_mul] at hk0
    have hm := Rat.mul_le_mul_of_nonneg_right hk0 (Rat.le_of_lt hk_pos)
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hk_pos)] at hm
  exact Rat.le_trans hinv_le (Rat.mul_le_mul_of_nonneg_left hgeR (Rat.le_of_lt hε))

end GameProofSpec
