-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace HubbardCoexistence.Proofs

open scoped BigOperators

/-- Section 8 core: For every `0 ≤ A ≤ 1`, the map `θ ↦ arccos(A cos θ)` is `1`-Lipschitz on
`[0, π / 2]`. -/
theorem sec_8_arccos_cos_lipschitz
    (A θ₁ θ₂ : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (h10 : 0 ≤ θ₁) (h1p : θ₁ ≤ Real.pi / 2)
    (h20 : 0 ≤ θ₂) (h2p : θ₂ ≤ Real.pi / 2) :
    |Real.arccos (A * Real.cos θ₁) - Real.arccos (A * Real.cos θ₂)| ≤ |θ₁ - θ₂| := by
  have hθ₁ : θ₁ ∈ Set.Icc 0 (Real.pi / 2) := ⟨h10, h1p⟩
  have hθ₂ : θ₂ ∈ Set.Icc 0 (Real.pi / 2) := ⟨h20, h2p⟩
  rcases eq_or_lt_of_le hA1 with rfl | hAlt
  · simp only [one_mul]
    rw [Real.arccos_cos hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos]),
        Real.arccos_cos hθ₂.1 (by linarith [hθ₂.2, Real.pi_pos])]
  · let f : ℝ → ℝ := fun θ => Real.arccos (A * Real.cos θ)
    have hbound : ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
        A * Real.cos θ ≠ -1 ∧ A * Real.cos θ ≠ 1 := by
      intro θ hθ
      have hc0 : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hprod_nonneg : 0 ≤ A * Real.cos θ := mul_nonneg hA0 hc0
      have hprod_lt : A * Real.cos θ < 1 := by nlinarith
      exact ⟨by linarith, ne_of_lt hprod_lt⟩
    have hderiv : ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
        HasDerivAt f (A * Real.sin θ / Real.sqrt (1 - (A * Real.cos θ) ^ 2)) θ := by
      intro θ hθ
      have hb := hbound θ hθ
      have hinner : HasDerivAt (fun t => A * Real.cos t) (A * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul A
      have hcomp := (Real.hasDerivAt_arccos hb.1 hb.2).comp θ hinner
      have hval : -(1 / Real.sqrt (1 - (A * Real.cos θ) ^ 2)) * (A * -Real.sin θ) =
          A * Real.sin θ / Real.sqrt (1 - (A * Real.cos θ) ^ 2) := by ring
      simpa only [f, Function.comp_def, hval] using hcomp
    have hderiv_le : ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
        ‖A * Real.sin θ / Real.sqrt (1 - (A * Real.cos θ) ^ 2)‖ ≤ 1 := by
      intro θ hθ
      have hsin : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      have hdenom_pos : 0 < 1 - (A * Real.cos θ) ^ 2 := by
        have hc : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
        have hA2 : A ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg (Real.cos θ)]
      have hsqrt_pos : 0 < Real.sqrt (1 - (A * Real.cos θ) ^ 2) := Real.sqrt_pos.mpr hdenom_pos
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hA0 hsin) (le_of_lt hsqrt_pos)),
          div_le_one hsqrt_pos]
      rw [← Real.sqrt_sq (mul_nonneg hA0 hsin)]
      apply Real.sqrt_le_sqrt
      have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hA2 : A ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := 1)
      (s := Set.Icc 0 (Real.pi / 2))
      (fun θ hθ => (hderiv θ hθ).hasDerivWithinAt)
      hderiv_le
      (convex_Icc 0 (Real.pi / 2))
      hθ₂ hθ₁
    simpa [f, Real.norm_eq_abs, one_mul] using hlip

/-- Section 8 core: Failure-probability product bound `1 - ∏_{x ∈ X} cos^2(α x) ≤ ∑_{x ∈ X} sin^2(α x)`. -/
theorem sec_8_prod_cos_sq_bound
    {ι : Type*} (X : Finset ι) (α : ι → ℝ) :
    1 - ∏ x ∈ X, (Real.cos (α x)) ^ 2 ≤ ∑ x ∈ X, (Real.sin (α x)) ^ 2 := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod_le : (∏ x ∈ s, (Real.cos (α x)) ^ 2) ≤ 1 := by
      clear ha ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.prod_insert hb]
        have hb0 : 0 ≤ (Real.cos (α b)) ^ 2 := sq_nonneg _
        have hb1 : (Real.cos (α b)) ^ 2 ≤ 1 := Real.cos_sq_le_one (α b)
        have ht0 : 0 ≤ ∏ x ∈ t, (Real.cos (α x)) ^ 2 :=
          Finset.prod_nonneg (fun _ _ => sq_nonneg _)
        nlinarith
    have hca_nonneg : 0 ≤ (Real.cos (α a)) ^ 2 := sq_nonneg _
    have hca_le : (Real.cos (α a)) ^ 2 ≤ 1 := Real.cos_sq_le_one (α a)
    have hsc : (Real.cos (α a)) ^ 2 + (Real.sin (α a)) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α a)
    have hmul : (1 - ∏ x ∈ s, (Real.cos (α x)) ^ 2) * (Real.cos (α a)) ^ 2 ≤
        1 - ∏ x ∈ s, (Real.cos (α x)) ^ 2 :=
      mul_le_of_le_one_right (by linarith) hca_le
    nlinarith

/-- Section 8 core: Positive saturated volume fraction bounds from `a p ≤ C_seg c` and
`∀ b > 0, c b^d ≤ C_poinc c b^{d+2} + 2 p`. -/
theorem sec_8_positive_fraction_algebra
    (d : Dim) (a C_seg C_poinc : ℝ)
    (ha : 0 < a) (hseg : 0 < C_seg) (hpoinc : 0 < C_poinc) :
    ∃ (c₀ c_lo C_hi : ℝ), 0 < c₀ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      ∀ (c p : ℝ), 0 < c → c < c₀ →
        a * p ≤ C_seg * c →
        (∀ b : ℝ, 0 < b → c * b ^ d.toReal ≤ C_poinc * c * b ^ (d.toReal + 2) + 2 * p) →
        c_lo * c ≤ p ∧ p ≤ C_hi * c ∧ C_hi * c < 1 := by
  let b₀ : ℝ := 1 / Real.sqrt (2 * C_poinc)
  have hb₀_pos : 0 < b₀ := by
    dsimp [b₀]
    exact div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hb₀_sq : b₀ ^ (2 : ℝ) = 1 / (2 * C_poinc) := by
    have hsq : b₀ ^ (2 : ℕ) = 1 / (2 * C_poinc) := by
      dsimp [b₀]
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have h2 : b₀ ^ (2 : ℝ) = b₀ ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2, hsq]
  let c₀ : ℝ := min 1 (a / (2 * C_seg))
  let c_lo : ℝ := b₀ ^ d.toReal / 4
  let C_hi : ℝ := C_seg / a
  refine ⟨c₀, c_lo, C_hi, ?_, ?_, ?_, ?_⟩
  · dsimp [c₀]
    exact lt_min one_pos (by positivity)
  · dsimp [c_lo]
    exact div_pos (Real.rpow_pos_of_pos hb₀_pos _) (by norm_num)
  · dsimp [C_hi]; positivity
  · intro c p hc_pos hc_lt hup hlow
    have hlow_b := hlow b₀ hb₀_pos
    have hpow_split : b₀ ^ (d.toReal + 2) = b₀ ^ d.toReal * b₀ ^ (2 : ℝ) :=
      Real.rpow_add hb₀_pos d.toReal 2
    rw [hpow_split, hb₀_sq] at hlow_b
    have hcancel : C_poinc * c * (b₀ ^ d.toReal * (1 / (2 * C_poinc))) =
        (1 / 2) * (c * b₀ ^ d.toReal) := by
      field_simp
    rw [hcancel] at hlow_b
    have hlo_bound : c_lo * c ≤ p := by
      dsimp [c_lo]; linarith
    have hhi_bound : p ≤ C_hi * c := by
      dsimp [C_hi]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    have hhi_lt_one : C_hi * c < 1 := by
      have hc_a : c < a / (2 * C_seg) := lt_of_lt_of_le hc_lt (min_le_right _ _)
      dsimp [C_hi]
      have h1 : (C_seg / a) * c < (C_seg / a) * (a / (2 * C_seg)) :=
        mul_lt_mul_of_pos_left hc_a (by positivity)
      have h2 : (C_seg / a) * (a / (2 * C_seg)) = 1 / 2 := by field_simp
      linarith
    exact ⟨hlo_bound, hhi_bound, hhi_lt_one⟩

end HubbardCoexistence.Proofs
