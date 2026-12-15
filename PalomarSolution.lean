-- SPDX-License-Identifier: Apache-2.0
module
public import Std
import GameProofSpec

/-!
# Palomar Verified Solution File (`PalomarSolution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Discharges all nine `PalomarChallenge.lean` theorem statements with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, and ZERO custom axioms, strictly within
`[propext, Classical.choice, Quot.sound]`, by bridging cleanly to `GameProofSpec`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GameProofSpec.Palomar

/-! ## Self-Contained Ordered Cauchy Reals `R` -/

def invNat (k : Nat) : Rat := (1 : Rat) / ((k + 1 : Nat) : Rat)

theorem rat_intCast_le {a b : Int} : ((a : Int) : Rat) ≤ ((b : Int) : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg, ← Rat.intCast_sub, Rat.intCast_nonneg]
  omega

theorem rat_natCast_le {a b : Nat} : ((a : Nat) : Rat) ≤ ((b : Nat) : Rat) ↔ a ≤ b := by
  have h1 : ((a : Nat) : Rat) = (((a : Int) : Rat)) := rfl
  have h2 : ((b : Nat) : Rat) = (((b : Int) : Rat)) := rfl
  rw [h1, h2, rat_intCast_le]
  omega

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have hge : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hne : (n : Rat) ≠ 0 := by
    intro heq
    have hcast : ((n : Int) : Rat) = ((0 : Int) : Rat) := by simpa using heq
    have : (n : Int) = 0 := Rat.intCast_inj.mp hcast
    omega
  exact Rat.lt_of_le_of_ne hge hne.symm

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem invNat_pos (k : Nat) : (0 : Rat) < invNat k :=
  rat_div_pos (by decide) (rat_natCast_pos (Nat.succ_pos k))

theorem invNat_nonneg (k : Nat) : (0 : Rat) ≤ invNat k :=
  Rat.le_of_lt (invNat_pos k)

theorem invNat_zero : invNat 0 = 1 := by
  unfold invNat
  rw [Rat.div_def, Rat.one_mul]
  have h1 : ((0 + 1 : Nat) : Rat) = 1 := by rfl
  rw [h1]
  have : (1 : Rat) * (1 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 1 (by decide)
  rwa [Rat.one_mul] at this

theorem invNat_le_invNat {a b : Nat} (h : a ≤ b) : invNat b ≤ invNat a := by
  unfold invNat
  have ha : (0 : Rat) < ((a + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos a)
  have hb : (0 : Rat) < ((b + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos b)
  have hab : ((a + 1 : Nat) : Rat) ≤ ((b + 1 : Nat) : Rat) :=
    rat_natCast_le.mpr (Nat.add_le_add_right h 1)
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hmul : (((b + 1 : Nat) : Rat)⁻¹ * ((a + 1 : Nat) : Rat)) * ((a + 1 : Nat) : Rat)⁻¹ ≤
      (((b + 1 : Nat) : Rat)⁻¹ * ((b + 1 : Nat) : Rat)) * ((a + 1 : Nat) : Rat)⁻¹ := by
    apply Rat.mul_le_mul_of_nonneg_right
    · exact Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (Rat.inv_pos.mpr hb))
    · exact Rat.le_of_lt (Rat.inv_pos.mpr ha)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt ha), Rat.mul_one,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hb), Rat.one_mul] at hmul
  exact hmul

theorem invNat_add_self (k : Nat) : invNat (2 * k + 1) + invNat (2 * k + 1) = invNat k := by
  unfold invNat
  have h1 : ((2 * k + 1 + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
    have hnat : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hnat, Rat.natCast_mul]
    rfl
  have hne : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos k))
  have h2 : (2 : Rat) * ((k + 1 : Nat) : Rat) ≠ 0 := by intro h; exact hne (by grind)
  rw [h1, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hstep : (2 * ((k + 1 : Nat) : Rat))⁻¹ * (2 * ((k + 1 : Nat) : Rat)) = 1 :=
    Rat.inv_mul_cancel _ h2
  have hstep2 : ((k + 1 : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat) = 1 :=
    Rat.inv_mul_cancel _ hne
  have hgoal : ((2 * ((k + 1 : Nat) : Rat))⁻¹ + (2 * ((k + 1 : Nat) : Rat))⁻¹) *
      ((k + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat) := by
    rw [hstep2]
    have : ((2 * ((k + 1 : Nat) : Rat))⁻¹ + (2 * ((k + 1 : Nat) : Rat))⁻¹) *
        ((k + 1 : Nat) : Rat) =
        (2 * ((k + 1 : Nat) : Rat))⁻¹ * (2 * ((k + 1 : Nat) : Rat)) := by grind
    rw [this, hstep]
  have hcancel := congrArg (· * ((k + 1 : Nat) : Rat)⁻¹) hgoal
  simp only [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hcancel
  exact hcancel

theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have h1 : Rat.divInt q.num (q.den : Int) = q := Rat.num_divInt_den q
  have h2 : Rat.divInt q.num (q.den : Int) = (q.num : Rat) / ((q.den : Int) : Rat) :=
    Rat.divInt_eq_div q.num (q.den : Int)
  exact h1.symm.trans h2


theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  unfold Rat.abs; split <;> grind

theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs; split <;> split <;> grind

theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs; split <;> constructor <;> intro h <;> grind

theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx := (rat_abs_le_iff x x.abs).mp Rat.le_refl
  have hy := (rat_abs_le_iff y y.abs).mp Rat.le_refl
  grind

theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  have : x - y = -(y - x) := by grind
  rw [this, rat_abs_neg]

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
      unfold Rat.abs; simp [hx, hy, hxy]
    · have hny : 0 ≤ -y := by grind
      have hxy : 0 ≤ -(x * y) := by have := Rat.mul_nonneg hx hny; grind
      unfold Rat.abs
      by_cases h0 : 0 ≤ x * y
      · simp [hx, hy, h0]; grind
      · simp [hx, hy, h0]; grind
  · have hnx : 0 ≤ -x := by grind
    by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ -(x * y) := by have := Rat.mul_nonneg hnx hy; grind
      unfold Rat.abs
      by_cases h0 : 0 ≤ x * y
      · simp [hx, hy, h0]; grind
      · simp [hx, hy, h0]; grind
    · have hny : 0 ≤ -y := by grind
      have hxy : 0 ≤ x * y := by have := Rat.mul_nonneg hnx hny; grind
      unfold Rat.abs; simp [hx, hy, hxy]; grind

theorem rat_abs_zero : (0 : Rat).abs = 0 := by decide

theorem rat_nat_bound (q : Rat) : ∃ B : Nat, q.abs ≤ (B : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hd : (1 : Rat) ≤ (q.den : Rat) := rat_natCast_le.mpr q.den_pos
  have hdpos : (0 : Rat) < (q.den : Rat) := rat_natCast_pos q.den_pos
  have habs : (q.num : Rat).abs = (q.num.natAbs : Rat) := by
    cases h : q.num with
    | ofNat n =>
      have hcast : ((Int.ofNat n : Int) : Rat) = (n : Rat) := rfl
      have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
      rw [hcast]; unfold Rat.abs; simp [hnn]
    | negSucc n =>
      have hneg : ¬ (0 : Rat) ≤ ((Int.negSucc n : Int) : Rat) := by
        intro hle
        have : (0 : Int) ≤ Int.negSucc n := Rat.intCast_nonneg.mp hle
        omega
      unfold Rat.abs; simp [hneg]
      have h1 : -((Int.negSucc n : Int) : Rat) = (((-Int.negSucc n : Int)) : Rat) :=
        (Rat.intCast_neg _).symm
      have h2 : (-Int.negSucc n : Int) = ((n + 1 : Nat) : Int) := rfl
      rw [h1, h2]
      change ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      rw [Rat.natCast_add]; rfl
  have hinv : ((q.den : Rat)⁻¹).abs = (q.den : Rat)⁻¹ := by
    have hp : 0 ≤ (q.den : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hdpos)
    unfold Rat.abs; simp [hp]
  have hinv1 : (q.den : Rat)⁻¹ ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt (Rat.inv_pos.mpr hdpos))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hdpos), Rat.mul_one] at hm
    exact hm
  have h1 : q.abs ≤ (q.num.natAbs : Rat) := by
    have hmul : q.abs = (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ := by
      have hqeq := rat_eq_num_div_den q
      have hsub := congrArg Rat.abs hqeq
      rw [Rat.div_def, rat_abs_mul, habs, hinv] at hsub
      exact hsub
    rw [hmul]
    calc (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ ≤ (q.num.natAbs : Rat) * 1 :=
          Rat.mul_le_mul_of_nonneg_left hinv1 Rat.natCast_nonneg
      _ = (q.num.natAbs : Rat) := Rat.mul_one _
  have h2 : (q.num.natAbs : Rat) ≤ ((q.num.natAbs + 1 : Nat) : Rat) :=
    rat_natCast_le.mpr (Nat.le_succ _)
  exact Rat.le_trans h1 h2

/-! ## Section 2. Cauchy Reals `R` -/

def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → (f m - f n).abs ≤ invNat k

structure CSeq where
  seq : Nat → Rat
  cauchy : IsCauchy seq

def CSeq.equiv (a b : CSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → (a.seq n - b.seq n).abs ≤ invNat k

theorem CSeq.equiv_refl (a : CSeq) : CSeq.equiv a a := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  have : a.seq n - a.seq n = 0 := by grind
  rw [this, rat_abs_zero]; exact invNat_nonneg k

theorem CSeq.equiv_symm {a b : CSeq} (h : CSeq.equiv a b) : CSeq.equiv b a := by
  intro k; obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [rat_abs_sub_comm]; exact hN n hn⟩

theorem CSeq.equiv_trans {a b c : CSeq} (hab : CSeq.equiv a b) (hbc : CSeq.equiv b c) :
    CSeq.equiv a c := by
  intro k
  obtain ⟨N1, h1⟩ := hab (2 * k + 1)
  obtain ⟨N2, h2⟩ := hbc (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have heq : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by grind
  rw [heq]
  have htri := rat_abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := invNat_add_self k
  grind

instance instSetoidCSeq : Setoid CSeq where
  r := CSeq.equiv
  iseqv := ⟨CSeq.equiv_refl, CSeq.equiv_symm, CSeq.equiv_trans⟩

def R : Type := Quotient instSetoidCSeq

theorem CSeq.bounded (a : CSeq) : ∃ B : Nat, 0 < B ∧ ∀ n : Nat, (a.seq n).abs ≤ (B : Rat) := by
  obtain ⟨N, hN⟩ := a.cauchy 0
  have hpref : ∀ M : Nat, ∃ B : Nat, ∀ n : Nat, n ≤ M → (a.seq n).abs ≤ (B : Rat) := by
    intro M
    induction M with
    | zero =>
      obtain ⟨B, hB⟩ := rat_nat_bound (a.seq 0)
      exact ⟨B, fun n hn => by cases hn; exact hB⟩
    | succ m ih =>
      obtain ⟨B1, hB1⟩ := ih
      obtain ⟨B2, hB2⟩ := rat_nat_bound (a.seq (m + 1))
      refine ⟨max B1 B2, fun n hn => ?_⟩
      by_cases hnm : n ≤ m
      · exact Rat.le_trans (hB1 n hnm) (rat_natCast_le.mpr (Nat.le_max_left _ _))
      · have heq : n = m + 1 := by omega
        subst heq
        exact Rat.le_trans hB2 (rat_natCast_le.mpr (Nat.le_max_right _ _))
  obtain ⟨B, hB⟩ := hpref N
  refine ⟨B + 1, Nat.succ_pos B, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Rat.le_trans (hB n hn) (rat_natCast_le.mpr (Nat.le_succ B))
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have hNle := hB N (Nat.le_refl N)
    have htri : (a.seq n).abs ≤ (a.seq n - a.seq N).abs + (a.seq N).abs := by
      have h1 := rat_abs_add (a.seq n - a.seq N) (a.seq N)
      have heq : (a.seq n - a.seq N) + a.seq N = a.seq n := by grind
      rwa [heq] at h1
    have hB1 : ((B + 1 : Nat) : Rat) = (B : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [invNat_zero] at hdiff
    grind

def CSeq.ofRat (q : Rat) : CSeq where
  seq := fun _ => q
  cauchy := fun k => ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := by grind
    rw [this, rat_abs_zero]; exact invNat_nonneg k⟩

def CSeq.add (a b : CSeq) : CSeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun k => by
    obtain ⟨N1, h1⟩ := a.cauchy (2 * k + 1)
    obtain ⟨N2, h2⟩ := b.cauchy (2 * k + 1)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := rat_abs_add (a.seq m - a.seq n) (b.seq m - b.seq n)
    have ha := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsum := invNat_add_self k
    grind

def CSeq.neg (a : CSeq) : CSeq where
  seq := fun n => -(a.seq n)
  cauchy := fun k => by
    obtain ⟨N, hN⟩ := a.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [this, rat_abs_neg]; exact hN m n hm hn

theorem invNat_mul_bound (M k : Nat) :
    let k' := 2 * M * (k + 1)
    invNat k' * (M : Rat) + (M : Rat) * invNat k' ≤ invNat k := by
  intro k'
  have hle : (2 * M * (k + 1) : Nat) ≤ k' + 1 := by omega
  have hpos1 : (0 : Rat) < ((k' + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k')
  have hpos2 : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  have hcast : (2 : Rat) * (M : Rat) * ((k + 1 : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := by
    have h2' : ((2 * M * (k + 1) : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := rat_natCast_le.mpr hle
    simpa [Rat.natCast_mul] using h2'
  unfold invNat
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hmul := Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt (Rat.inv_pos.mpr hpos1))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos1)] at hmul
  have hmul2 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hpos2))
  have hlhs : ((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat) * ((k + 1 : Nat) : Rat)) *
      ((k + 1 : Nat) : Rat)⁻¹ =
      ((k' + 1 : Nat) : Rat)⁻¹ * (M : Rat) + (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹ := by
    have hinv := Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (Rat.ne_of_gt hpos2)
    calc ((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat) * ((k + 1 : Nat) : Rat)) * ((k + 1 : Nat) : Rat)⁻¹
        = (((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat))) * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
      _ = (((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat))) * 1 := by rw [hinv]
      _ = ((k' + 1 : Nat) : Rat)⁻¹ * (M : Rat) + (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹ := by grind
  rw [hlhs, Rat.one_mul] at hmul2
  exact hmul2

def CSeq.mul (a b : CSeq) : CSeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun k => by
    obtain ⟨Ba, _, hBa⟩ := a.bounded
    obtain ⟨Bb, _, hBb⟩ := b.bounded
    let M := max Ba Bb
    let k' := 2 * M * (k + 1)
    obtain ⟨N1, h1⟩ := a.cauchy k'
    obtain ⟨N2, h2⟩ := b.cauchy k'
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := rat_abs_add ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [rat_abs_mul, rat_abs_mul] at htri
    have hda := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hdb := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hBm : (b.seq m).abs ≤ (M : Rat) := Rat.le_trans (hBb m) (rat_natCast_le.mpr (Nat.le_max_right _ _))
    have hAn : (a.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBa n) (rat_natCast_le.mpr (Nat.le_max_left _ _))
    have ht1 : (a.seq m - a.seq n).abs * (b.seq m).abs ≤ invNat k' * (M : Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hda (rat_abs_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hBm (invNat_nonneg k'))
    have ht2 : (a.seq n).abs * (b.seq m - b.seq n).abs ≤ (M : Rat) * invNat k' :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hAn (rat_abs_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hdb Rat.natCast_nonneg)
    have hstep := invNat_mul_bound M k
    grind

theorem CSeq.add_equiv {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.add a1 b1 ≈ CSeq.add a2 b2 := by
  intro k
  obtain ⟨N1, h1⟩ := ha (2 * k + 1)
  obtain ⟨N2, h2⟩ := hb (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)).abs ≤ invNat k
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by grind
  rw [heq]
  have htri := rat_abs_add (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  have hha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hhb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := invNat_add_self k
  grind

theorem CSeq.neg_equiv {a1 a2 : CSeq} (ha : a1 ≈ a2) : CSeq.neg a1 ≈ CSeq.neg a2 := by
  intro k; obtain ⟨N, hN⟩ := ha k
  refine ⟨N, fun n hn => ?_⟩
  change (-a1.seq n - -a2.seq n).abs ≤ invNat k
  have : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by grind
  rw [this, rat_abs_neg]; exact hN n hn

theorem CSeq.mul_equiv {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.mul a1 b1 ≈ CSeq.mul a2 b2 := by
  intro k
  obtain ⟨Ba, _, hBa⟩ := a2.bounded
  obtain ⟨Bb, _, hBb⟩ := b1.bounded
  let M := max Ba Bb
  let k' := 2 * M * (k + 1)
  obtain ⟨N1, h1⟩ := ha k'
  obtain ⟨N2, h2⟩ := hb k'
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change (a1.seq n * b1.seq n - a2.seq n * b2.seq n).abs ≤ invNat k
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by grind
  rw [heq]
  have htri := rat_abs_add ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [rat_abs_mul, rat_abs_mul] at htri
  have hda := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hdb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hBm : (b1.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBb n) (rat_natCast_le.mpr (Nat.le_max_right _ _))
  have hAn : (a2.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBa n) (rat_natCast_le.mpr (Nat.le_max_left _ _))
  have ht1 : (a1.seq n - a2.seq n).abs * (b1.seq n).abs ≤ invNat k' * (M : Rat) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hda (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hBm (invNat_nonneg k'))
  have ht2 : (a2.seq n).abs * (b1.seq n - b2.seq n).abs ≤ (M : Rat) * invNat k' :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hAn (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hdb Rat.natCast_nonneg)
  have hstep := invNat_mul_bound M k
  grind

def R.ofRat (q : Rat) : R := Quotient.mk instSetoidCSeq (CSeq.ofRat q)
def R.ofInt (z : Int) : R := R.ofRat (z : Rat)
def R.ofNat (n : Nat) : R := R.ofRat (n : Rat)

instance : Zero R := ⟨R.ofRat 0⟩
instance : One R := ⟨R.ofRat 1⟩
instance {n : Nat} : OfNat R n := ⟨R.ofNat n⟩
instance : Add R := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (CSeq.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (CSeq.add_equiv ha hb))⟩
instance : Neg R := ⟨Quotient.lift (fun a => Quotient.mk _ (CSeq.neg a))
  (fun _ _ ha => Quotient.sound (CSeq.neg_equiv ha))⟩
instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Mul R := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (CSeq.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (CSeq.mul_equiv ha hb))⟩


def CSeq.le (a b : CSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + invNat k

theorem CSeq.le_congr {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.le a1 b1 ↔ CSeq.le a2 b2 := by
  have fwd : ∀ {x1 x2 y1 y2 : CSeq}, x1 ≈ x2 → y1 ≈ y2 → CSeq.le x1 y1 → CSeq.le x2 y2 := by
    intro x1 x2 y1 y2 hx hy hxy k
    let k1 := 2 * k + 1
    let k2 := 2 * k1 + 1
    obtain ⟨N1, h1⟩ := hx k2
    obtain ⟨N2, h2⟩ := hy k2
    obtain ⟨N3, h3⟩ := hxy k1
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have hha := (rat_abs_le_iff _ _).mp (h1 n hn1)
    have hhb := (rat_abs_le_iff _ _).mp (h2 n hn2)
    have hhc := h3 n hn3
    have hs1 := invNat_add_self k
    have hs2 := invNat_add_self k1
    grind
  exact ⟨fwd ha hb, fwd (CSeq.equiv_symm ha) (CSeq.equiv_symm hb)⟩

def R.le : R → R → Prop :=
  Quotient.lift₂ CSeq.le (fun _ _ _ _ ha hb => propext (CSeq.le_congr ha hb))

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

def R.abs_le (x b : R) : Prop := -b ≤ x ∧ x ≤ b

/-! ## Problem-Specific Definitions -/

def AsymptoticEq (a b : Nat → R) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → R.abs_le (a N - b N) (R.ofRat ε * b N)

def tableLookup (tbl : List R) (fallback : Nat → R) (N : Nat) : R :=
  match tbl[N]? with
  | some v => v
  | none => fallback N

inductive ExpLogExpr where
  | const (z : Int)
  | var
  | add (a b : ExpLogExpr)
  | sub (a b : ExpLogExpr)
  | mul (a b : ExpLogExpr)
  | div (a b : ExpLogExpr)
  | exp (a : ExpLogExpr)
  | log (a : ExpLogExpr)
  | sqrt (a : ExpLogExpr)
  deriving DecidableEq

def exprSize : ExpLogExpr → Nat
  | .const z => 1 + z.natAbs
  | .var => 1
  | .add a b => 1 + exprSize a + exprSize b
  | .sub a b => 1 + exprSize a + exprSize b
  | .mul a b => 1 + exprSize a + exprSize b
  | .div a b => 1 + exprSize a + exprSize b
  | .exp a => 1 + exprSize a
  | .log a => 1 + exprSize a
  | .sqrt a => 1 + exprSize a

def intsUpTo (B : Nat) : List Int :=
  (List.range (B + 1)).flatMap (fun n : Nat => [(n : Int), -((n : Int))])

def allExprsLe : Nat → List ExpLogExpr
  | 0 => []
  | B + 1 =>
    let prev := allExprsLe B
    let consts := (intsUpTo B).map ExpLogExpr.const
    let vars := [ExpLogExpr.var]
    let unaries := prev.map ExpLogExpr.exp ++ prev.map ExpLogExpr.log ++ prev.map ExpLogExpr.sqrt
    let binaries := prev.flatMap (fun a =>
      prev.flatMap (fun b => [ExpLogExpr.add a b, ExpLogExpr.sub a b, ExpLogExpr.mul a b, ExpLogExpr.div a b]))
    prev ++ consts ++ vars ++ unaries ++ binaries

def exprBehrend : ExpLogExpr :=
  .mul .var (.exp (.mul (.const (-3)) (.sqrt (.log .var))))

def exprKelleyMeka : ExpLogExpr :=
  .mul .var (.exp (.sub (.const 0) (.exp (.div (.log (.log .var)) (.const 12)))))

def exprRoth : ExpLogExpr :=
  .div .var (.log (.log .var))

def exprLinear : ExpLogExpr := .var

def behrendLoss (α β x : Rat) (d : Nat) : Rat :=
  α * (d : Rat) + β * x / (d : Rat)

def floorLogAux (M : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < M then 0 else 1 + floorLogAux M fuel (n / M)

def floorLog (M N : Nat) : Nat := floorLogAux M N N

def fixedRadixCount (M : Nat) (lam : Rat) (N : Nat) : R :=
  R.ofRat (lam ^ (floorLog M N))

def SmoothAdjacentRatio (g : Nat → R) : Prop :=
  AsymptoticEq (fun N => g (N + 1)) g


/-! ## Exact Isomorphism Bridges to Core `GameProofSpec` -/

private def toCoreCSeq (a : CSeq) : GameProofSpec.CSeq := ⟨a.seq, a.cauchy⟩
private def ofCoreCSeq (a : GameProofSpec.CSeq) : CSeq := ⟨a.seq, a.cauchy⟩

private def toCoreR : R → GameProofSpec.R :=
  Quotient.lift (fun a => Quotient.mk GameProofSpec.instSetoidCSeq (toCoreCSeq a))
    (fun _ _ h => Quotient.sound h)

private def ofCoreR : GameProofSpec.R → R :=
  Quotient.lift (fun a => Quotient.mk instSetoidCSeq (ofCoreCSeq a))
    (fun _ _ h => Quotient.sound h)

private theorem toCoreR_ofCoreR (x : GameProofSpec.R) : toCoreR (ofCoreR x) = x := by
  induction x using Quotient.ind with | _ a => rfl

private theorem ofCoreR_toCoreR (x : R) : ofCoreR (toCoreR x) = x := by
  induction x using Quotient.ind with | _ a => rfl

private theorem toCoreR_inj {x y : R} (h : toCoreR x = toCoreR y) : x = y := by
  rw [← ofCoreR_toCoreR x, ← ofCoreR_toCoreR y, h]

private theorem toCoreR_ofRat (q : Rat) : toCoreR (R.ofRat q) = GameProofSpec.R.ofRat q := rfl
private theorem toCoreR_zero : toCoreR 0 = 0 := rfl

private theorem toCoreR_neg (x : R) : toCoreR (-x) = -(toCoreR x) := by
  induction x using Quotient.ind with | _ a => rfl

private theorem toCoreR_sub (x y : R) : toCoreR (x - y) = toCoreR x - toCoreR y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => rfl

private theorem toCoreR_mul (x y : R) : toCoreR (x * y) = toCoreR x * toCoreR y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => rfl

private theorem toCoreR_le_iff (x y : R) : toCoreR x ≤ toCoreR y ↔ x ≤ y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => exact Iff.rfl

private theorem toCoreR_lt_iff (x y : R) : toCoreR x < toCoreR y ↔ x < y := by
  change (toCoreR x ≤ toCoreR y ∧ ¬ toCoreR y ≤ toCoreR x) ↔ (x ≤ y ∧ ¬ y ≤ x)
  rw [toCoreR_le_iff, toCoreR_le_iff]

private theorem toCoreR_abs_le_iff (x b : R) :
    GameProofSpec.R.abs_le (toCoreR x) (toCoreR b) ↔ R.abs_le x b := by
  unfold GameProofSpec.R.abs_le R.abs_le
  rw [← toCoreR_neg, toCoreR_le_iff, toCoreR_le_iff]

private theorem asymptoticEq_iff (a b : Nat → R) :
    AsymptoticEq a b ↔ GameProofSpec.AsymptoticEq (fun n => toCoreR (a n)) (fun n => toCoreR (b n)) := by
  unfold AsymptoticEq GameProofSpec.AsymptoticEq
  constructor <;> intro h ε hε <;> obtain ⟨N0, hN0⟩ := h ε hε <;> refine ⟨N0, fun N hN => ?_⟩
  · have h1 := (toCoreR_abs_le_iff _ _).mpr (hN0 N hN)
    simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat] at h1
    exact h1
  · have h1 := hN0 N hN
    rw [← toCoreR_abs_le_iff]
    simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat]
    exact h1

private theorem tableLookup_toCore (tbl : List R) (fb : Nat → R) (N : Nat) :
    toCoreR (tableLookup tbl fb N) = GameProofSpec.tableLookup (tbl.map toCoreR) (fun n => toCoreR (fb n)) N := by
  unfold tableLookup GameProofSpec.tableLookup
  rw [List.getElem?_map]
  cases tbl[N]? <;> rfl

private def toCoreExpr : ExpLogExpr → GameProofSpec.ExpLogExpr
  | .const z => .const z
  | .var => .var
  | .add a b => .add (toCoreExpr a) (toCoreExpr b)
  | .sub a b => .sub (toCoreExpr a) (toCoreExpr b)
  | .mul a b => .mul (toCoreExpr a) (toCoreExpr b)
  | .div a b => .div (toCoreExpr a) (toCoreExpr b)
  | .exp a => .exp (toCoreExpr a)
  | .log a => .log (toCoreExpr a)
  | .sqrt a => .sqrt (toCoreExpr a)

private def ofCoreExpr : GameProofSpec.ExpLogExpr → ExpLogExpr
  | .const z => .const z
  | .var => .var
  | .add a b => .add (ofCoreExpr a) (ofCoreExpr b)
  | .sub a b => .sub (ofCoreExpr a) (ofCoreExpr b)
  | .mul a b => .mul (ofCoreExpr a) (ofCoreExpr b)
  | .div a b => .div (ofCoreExpr a) (ofCoreExpr b)
  | .exp a => .exp (ofCoreExpr a)
  | .log a => .log (ofCoreExpr a)
  | .sqrt a => .sqrt (ofCoreExpr a)

private theorem ofCoreExpr_toCoreExpr (e : ExpLogExpr) : ofCoreExpr (toCoreExpr e) = e := by
  induction e <;> simp [toCoreExpr, ofCoreExpr, *]

private theorem toCoreExpr_ofCoreExpr (e : GameProofSpec.ExpLogExpr) : toCoreExpr (ofCoreExpr e) = e := by
  induction e <;> simp [toCoreExpr, ofCoreExpr, *]

private theorem toCoreExpr_inj {e1 e2 : ExpLogExpr} (h : toCoreExpr e1 = toCoreExpr e2) : e1 = e2 := by
  rw [← ofCoreExpr_toCoreExpr e1, ← ofCoreExpr_toCoreExpr e2, h]

private theorem exprSize_toCore (e : ExpLogExpr) : GameProofSpec.exprSize (toCoreExpr e) = exprSize e := by
  induction e <;> simp [exprSize, GameProofSpec.exprSize, toCoreExpr, *]

private theorem allExprsLe_map (B : Nat) : (allExprsLe B).map toCoreExpr = GameProofSpec.allExprsLe B := by
  induction B with
  | zero => rfl
  | succ k ih =>
    simp only [allExprsLe, GameProofSpec.allExprsLe, ← ih,
      List.map_append, List.map_map, List.map_flatMap, List.flatMap_map]
    rfl

private theorem map_toCoreR_ofCoreR (L : List GameProofSpec.R) :
    (L.map ofCoreR).map toCoreR = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, toCoreR_ofCoreR, ih]

private theorem floorLogAux_eq (M fuel n : Nat) : floorLogAux M fuel n = GameProofSpec.floorLogAux M fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ f ih => simp only [floorLogAux, GameProofSpec.floorLogAux, ih]

private theorem floorLog_eq (M N : Nat) : floorLog M N = GameProofSpec.floorLog M N :=
  floorLogAux_eq M N N

private theorem fixedRadixCount_toCore (M : Nat) (lam : Rat) (N : Nat) :
    toCoreR (fixedRadixCount M lam N) = GameProofSpec.fixedRadixCount M lam N := by
  unfold fixedRadixCount GameProofSpec.fixedRadixCount
  rw [floorLog_eq]; rfl

/-! ## Discharging All Nine Palomar Challenge Theorems -/

theorem naive_existential_spec_vacuous :
    (∀ (r : Nat → R), (∀ N, 0 ≤ r N) → ∃ f : Nat → R, AsymptoticEq r f) ∧
    (∀ (r : Nat → R), (∀ N, 0 < r N) → ∃ f : Nat → R, (∀ N, f N ≠ r N) ∧ AsymptoticEq r f) := by
  have ⟨h1, h2⟩ := GameProofSpec.naive_existential_spec_vacuous
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨f, hf⟩ := h1 (fun N => toCoreR (r N)) (fun N => (toCoreR_le_iff 0 (r N)).mpr (hr N))
    refine ⟨fun N => ofCoreR (f N), (asymptoticEq_iff _ _).mpr ?_⟩
    simpa only [toCoreR_ofCoreR] using hf
  · obtain ⟨f, hne, hf⟩ := h2 (fun N => toCoreR (r N)) (fun N => (toCoreR_lt_iff 0 (r N)).mpr (hr N))
    refine ⟨fun N => ofCoreR (f N), fun N heq => hne N ?_, (asymptoticEq_iff _ _).mpr ?_⟩
    · have hc := congrArg toCoreR heq
      rwa [toCoreR_ofCoreR] at hc
    · simpa only [toCoreR_ofCoreR] using hf

theorem finite_table_lookup_exploit (M : Nat) (r fallback : Nat → R) (hfb : ∀ N, 0 ≤ fallback N) :
    ∃ tbl : List R,
      tbl.length = M ∧
      (∀ N : Nat, N < M → tableLookup tbl fallback N = r N) ∧
      AsymptoticEq (tableLookup tbl fallback) fallback := by
  obtain ⟨tbl, hlen, hmatch, hasymp⟩ :=
    GameProofSpec.finite_table_lookup_exploit M (fun N => toCoreR (r N)) (fun N => toCoreR (fallback N))
      (fun N => (toCoreR_le_iff 0 (fallback N)).mpr (hfb N))
  refine ⟨tbl.map ofCoreR, by simp [hlen], ?_, ?_⟩
  · intro N hN
    apply toCoreR_inj
    rw [tableLookup_toCore, map_toCoreR_ofCoreR]
    exact hmatch N hN
  · rw [asymptoticEq_iff]
    have hfun : (fun n => toCoreR (tableLookup (tbl.map ofCoreR) fallback n)) =
        GameProofSpec.tableLookup tbl (fun n => toCoreR (fallback n)) := by
      funext n; rw [tableLookup_toCore, map_toCoreR_ofCoreR]
    rwa [hfun]

theorem allExprsLe_complete (B : Nat) (e : ExpLogExpr) (he : exprSize e ≤ B) :
    e ∈ allExprsLe B := by
  have hmem := GameProofSpec.allExprsLe_complete B (toCoreExpr e) (by rw [exprSize_toCore]; exact he)
  rw [← allExprsLe_map] at hmem
  obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
  rwa [toCoreExpr_inj heq] at he'

theorem bounded_syntax_defeats_infinite_family (eval : ExpLogExpr → (Nat → R)) (B : Nat)
    (F : Nat → (Nat → R))
    (hdist : ∀ i j : Nat, ∀ g : Nat → R, AsymptoticEq (F i) g → AsymptoticEq (F j) g → i = j) :
    ∃ m : Nat, m ≤ (allExprsLe B).length ∧
      ∀ e : ExpLogExpr, exprSize e ≤ B → ¬ AsymptoticEq (F m) (eval e) := by
  have hdist' : ∀ i j : Nat, ∀ g : Nat → GameProofSpec.R,
      GameProofSpec.AsymptoticEq (fun n => toCoreR (F i n)) g →
      GameProofSpec.AsymptoticEq (fun n => toCoreR (F j n)) g → i = j := fun i j g hi hj => by
    apply hdist i j (fun n => ofCoreR (g n))
    · exact (asymptoticEq_iff _ _).mpr (by simpa only [toCoreR_ofCoreR] using hi)
    · exact (asymptoticEq_iff _ _).mpr (by simpa only [toCoreR_ofCoreR] using hj)
  obtain ⟨m, hm, hno⟩ := GameProofSpec.bounded_syntax_defeats_infinite_family
    (fun e n => toCoreR (eval (ofCoreExpr e) n)) B (fun i n => toCoreR (F i n)) hdist'
  have hlen : (allExprsLe B).length = (GameProofSpec.allExprsLe B).length := by
    rw [← allExprsLe_map, List.length_map]
  refine ⟨m, by omega, fun e he hasymp => ?_⟩
  have hasymp' := (asymptoticEq_iff _ _).mp hasymp
  apply hno (toCoreExpr e) (by rw [exprSize_toCore]; exact he)
  simpa only [ofCoreExpr_toCoreExpr] using hasymp'

theorem classical_asymptotics_tiny_size :
    exprSize exprLinear = 1 ∧
    exprSize exprRoth = 5 ∧
    exprSize exprBehrend = 11 ∧
    exprSize exprKelleyMeka = 23 ∧
    exprSize exprBehrend ≤ 25 ∧
    exprSize exprKelleyMeka ≤ 25 := by
  decide

theorem discrete_dim_resonance_exact_zero {α β : Rat} (hα : 0 < α) (hβ : 0 < β) {d : Nat} (hd : 1 ≤ d) :
    let xd : Rat := (α / β) * ((d * d : Nat) : Rat)
    behrendLoss α β xd d = 2 * α * (d : Rat) ∧
    ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xd m - 2 * α * (d : Rat) =
        α * (((m : Rat) - (d : Rat)) * ((m : Rat) - (d : Rat))) / (m : Rat) ∧
      2 * α * (d : Rat) ≤ behrendLoss α β xd m :=
  GameProofSpec.discrete_dim_resonance_exact_zero hα hβ hd

theorem discrete_dim_antiresonance_exact_quarter_inv {α β : Rat} (hα : 0 < α) (hβ : 0 < β) {d : Nat} (hd : 1 ≤ d) :
    let xh : Rat := (α / β) * (((d : Rat) + (1 : Rat) / 2) * ((d : Rat) + (1 : Rat) / 2))
    let smooth : Rat := α * (2 * (d : Rat) + 1)
    behrendLoss α β xh (d + 1) - smooth = α / (4 * ((d + 1 : Nat) : Rat)) ∧
    ∀ m : Nat, 1 ≤ m →
      behrendLoss α β xh m - smooth =
        α * ((2 * (m : Rat) - 2 * (d : Rat) - 1) * (2 * (m : Rat) - 2 * (d : Rat) - 1)) / (4 * (m : Rat)) ∧
      α / (4 * ((d + 1 : Nat) : Rat)) ≤ behrendLoss α β xh m - smooth :=
  GameProofSpec.discrete_dim_antiresonance_exact_quarter_inv hα hβ hd

theorem fixed_radix_literal_asymptotic_impossible {M : Nat} (hM : 2 ≤ M)
    {lam : Rat} (hlam_pos : 0 < lam) (hlam_ne1 : lam ≠ 1) :
    (∀ k : Nat, fixedRadixCount M lam (M ^ (k + 1)) = R.ofRat lam * fixedRadixCount M lam (M ^ (k + 1) - 1)) ∧
    ∀ g : Nat → R, (∀ N, 0 < g N) → SmoothAdjacentRatio g →
      ¬ AsymptoticEq (fixedRadixCount M lam) g := by
  have ⟨hjump, himp⟩ := GameProofSpec.fixed_radix_literal_asymptotic_impossible hM hlam_pos hlam_ne1
  refine ⟨fun k => toCoreR_inj ?_, fun g hg hsm hasymp => ?_⟩
  · rw [toCoreR_mul, toCoreR_ofRat, fixedRadixCount_toCore, fixedRadixCount_toCore]
    exact hjump k
  · have hg' : ∀ N, 0 < toCoreR (g N) := fun N => (toCoreR_lt_iff 0 (g N)).mpr (hg N)
    have hsm' : GameProofSpec.SmoothAdjacentRatio (fun N => toCoreR (g N)) :=
      (asymptoticEq_iff (fun N => g (N + 1)) g).mp hsm
    have hasymp' : GameProofSpec.AsymptoticEq (GameProofSpec.fixedRadixCount M lam) (fun N => toCoreR (g N)) := by
      have h1 := (asymptoticEq_iff (fixedRadixCount M lam) g).mp hasymp
      have hfun : (fun N => toCoreR (fixedRadixCount M lam N)) = GameProofSpec.fixedRadixCount M lam := by
        funext N; exact fixedRadixCount_toCore M lam N
      rwa [hfun] at h1
    exact himp (fun N => toCoreR (g N)) hg' hsm' hasymp'

theorem fixed_radix_log_asymptotic_succeeds {M : Nat} (hM : 2 ≤ M) :
    ∀ ε : Rat, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      let k := floorLog M N
      1 ≤ k ∧ ((k + 1 : Nat) : Rat) - (k : Rat) ≤ ε * (k : Rat) := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := GameProofSpec.fixed_radix_log_asymptotic_succeeds hM ε hε
  refine ⟨N0, fun N hN => ?_⟩
  simpa only [floorLog_eq] using hN0 N hN


end GameProofSpec.Palomar
