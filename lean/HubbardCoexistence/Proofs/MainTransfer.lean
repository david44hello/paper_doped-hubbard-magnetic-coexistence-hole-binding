-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.Inputs
import HubbardCoexistence.Proofs.AnalyticCores
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HubbardCoexistence.Proofs

/-- Helper: algebraic identity `X_h - Y_h = (E_h - E_0) - b_h`. -/
lemma excessX_sub_excessY (d : Dim) (E_h E_0 F_h F_0 U : ℝ) (h : ℕ) :
    excessX d E_h E_0 U h - excessY d F_h F_0 h = (E_h - E_0) - shiftB F_h F_0 U h := by
  unfold excessX excessY shiftB
  ring

/-- Helper: `polaronR d U` grows monotonically and reaches any `R₀ > 0` for `U ≥ 4 * R₀^(d+2)`. -/
lemma polaronR_ge_of_U_ge (d : Dim) {R₀ U : ℝ} (hR₀ : 0 < R₀)
    (hU : 4 * R₀ ^ (d.toReal + 2) ≤ U) :
    R₀ ≤ polaronR d U := by
  have hd2 : 0 < d.toReal + 2 := by cases d <;> norm_num [Dim.toReal]
  have hU_pos : 0 < U := by
    have : 0 < 4 * R₀ ^ (d.toReal + 2) := by positivity
    linarith
  have hdiv : R₀ ^ (d.toReal + 2) ≤ U / 4 := by linarith
  have hJ_le : exchangeJ U ≤ (R₀ ^ (d.toReal + 2))⁻¹ := by
    unfold exchangeJ
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    simpa [inv_div] using hdiv
  have h1 : ((R₀ ^ (d.toReal + 2))⁻¹) ^ (-(1 : ℝ) / (d.toReal + 2)) ≤ polaronR d U := by
    unfold polaronR
    apply Real.rpow_le_rpow_of_nonpos (by unfold exchangeJ; positivity) hJ_le
    have : 0 < (1 : ℝ) / (d.toReal + 2) := by positivity
    have hneg : -(1 : ℝ) / (d.toReal + 2) = -((1 : ℝ) / (d.toReal + 2)) := by ring
    linarith
  have h2 : ((R₀ ^ (d.toReal + 2))⁻¹) ^ (-(1 : ℝ) / (d.toReal + 2)) = R₀ := by
    rw [← Real.rpow_neg (le_of_lt hR₀), ← Real.rpow_mul (le_of_lt hR₀)]
    have hexp : -(d.toReal + 2) * (-(1 : ℝ) / (d.toReal + 2)) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  rwa [h2] at h1

/-- Proposition 3.2: Crossover energy bounds in the projected `t-J` model. -/
theorem prop_3_2_crossover
    {d : Dim} (M : HubbardTheory d) (K : KineticExclusionInputs M) :
    ∃ (R₀ C_box c_d C_d : ℝ), 0 < R₀ ∧ 0 < C_box ∧ 0 < c_d ∧ 0 < C_d ∧
      ∀ (L : ℕ) (U : ℝ) (h : ℕ),
        IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → C_box * polaronR d U ≤ (L : ℝ) →
        1 ≤ h → h ≤ torusSites d L →
        c_d * (h : ℝ) * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) ≤
          M.Y L U h ∧
        M.Y L U h ≤
          C_d * (h : ℝ) * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) := by
  let cR : ℝ := min (K.c_dim / (2 * K.C_plaq)) (K.c_dim / 2)
  have hcR_pos : 0 < cR := by
    have h1 : 0 < K.c_dim / (2 * K.C_plaq) := div_pos K.hc_dim_pos (by linarith [K.hC_plaq_pos])
    have h2 : 0 < K.c_dim / 2 := by linarith [K.hc_dim_pos]
    exact lt_min h1 h2
  let c_one : ℝ := cR / max 1 (K.C_box ^ (-(2 : ℝ)))
  have hc_one_pos : 0 < c_one := div_pos hcR_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let c_d : ℝ := min (min cR K.c_excl) c_one
  have hc_d_pos : 0 < c_d := lt_min (lt_min hcR_pos K.hc_excl_pos) hc_one_pos
  let R₀ : ℝ := max K.R_cross 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R₀, K.C_box, c_d, 37 * K.C_upper, hR₀_pos, K.hC_box_pos, hc_d_pos,
    by positivity [K.hC_upper_pos], ?_⟩
  intro L U h hL hU hR hLbox hh1 hhN
  have hR_cross_le : K.R_cross ≤ polaronR d U := le_trans (le_max_left _ _) hR
  have hR_ge1 : 1 ≤ polaronR d U := le_trans (le_max_right _ _) hR
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hh1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 4 ≤ L := hL.1
    exact_mod_cast (by omega : 0 < L)
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hδ_pos : 0 < holeDensity d L h := by
    unfold holeDensity torusSites
    have hpow_pos : (0 : ℝ) < ((L ^ d.toNat : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; positivity
    exact div_pos hh_pos hpow_pos
  -- Derive the upper bound from the polarized-cube trial by choosing s = max 1 ⌊min(R, δ^{-1/d}/3)⌋
  have hY_upper : M.Y L U h ≤ 37 * K.C_upper * (h : ℝ) *
      max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) := by
    let δ : ℝ := holeDensity d L h
    let m : ℝ := min (polaronR d U) (δ ^ (-(1 : ℝ) / d.toReal) / 3)
    let s : ℕ := max 1 (Nat.floor m)
    have hs1 : 1 ≤ s := le_max_left _ _
    have hLd_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toReal := by
      unfold torusSites
      rw [Nat.cast_pow]
      cases d <;> norm_num [Dim.toNat, Dim.toReal]
    have h_rpow_le_L : (h : ℝ) ^ ((1 : ℝ) / d.toReal) ≤ (L : ℝ) := by
      have hhN' : (h : ℝ) ≤ (L : ℝ) ^ d.toReal := by
        rw [← hLd_eq]; exact_mod_cast hhN
      calc (h : ℝ) ^ ((1 : ℝ) / d.toReal)
          ≤ ((L : ℝ) ^ d.toReal) ^ ((1 : ℝ) / d.toReal) :=
            Real.rpow_le_rpow (le_of_lt hh_pos) hhN' (by positivity)
        _ = (L : ℝ) := by
            rw [← Real.rpow_mul (le_of_lt hL_pos)]
            have : d.toReal * ((1 : ℝ) / d.toReal) = 1 := by field_simp
            rw [this, Real.rpow_one]
    have hδ_inv : δ ^ (-(1 : ℝ) / d.toReal) = (L : ℝ) / (h : ℝ) ^ ((1 : ℝ) / d.toReal) := by
      change ((h : ℝ) / (torusSites d L : ℝ)) ^ (-(1 : ℝ) / d.toReal) = _
      rw [hLd_eq, Real.div_rpow (le_of_lt hh_pos) (by positivity)]
      have h1 : (h : ℝ) ^ (-(1 : ℝ) / d.toReal) = ((h : ℝ) ^ ((1 : ℝ) / d.toReal))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hh_pos)]; congr 1; ring
      have h2 : ((L : ℝ) ^ d.toReal) ^ (-(1 : ℝ) / d.toReal) = (L : ℝ)⁻¹ := by
        rw [← Real.rpow_mul (le_of_lt hL_pos)]
        have : d.toReal * (-(1 : ℝ) / d.toReal) = -(1 : ℝ) := by field_simp
        rw [this, Real.rpow_neg_one]
      rw [h1, h2, div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      ring
    have hs_fit : (h : ℝ) ^ ((1 : ℝ) / d.toReal) * (s : ℝ) ≤ (L : ℝ) := by
      rcases le_total (Nat.floor m) 1 with hfl1 | hfl1
      · have hs_eq : s = 1 := max_eq_left hfl1
        rw [hs_eq]
        simpa using h_rpow_le_L
      · have hs_eq : s = Nat.floor m := max_eq_right hfl1
        rw [hs_eq]
        have hm_pos : 0 < m := lt_min hR_pos (by positivity)
        have hfl_le : (Nat.floor m : ℝ) ≤ m := Nat.floor_le (le_of_lt hm_pos)
        have hm_le : m ≤ δ ^ (-(1 : ℝ) / d.toReal) / 3 := min_le_right _ _
        have hs_le : (Nat.floor m : ℝ) ≤ (L : ℝ) / (h : ℝ) ^ ((1 : ℝ) / d.toReal) := by
          have : δ ^ (-(1 : ℝ) / d.toReal) / 3 ≤ δ ^ (-(1 : ℝ) / d.toReal) := by
            have : 0 ≤ δ ^ (-(1 : ℝ) / d.toReal) := by positivity
            linarith
          rw [← hδ_inv]
          exact le_trans hfl_le (le_trans hm_le this)
        have hhr_pos : 0 < (h : ℝ) ^ ((1 : ℝ) / d.toReal) := Real.rpow_pos_of_pos hh_pos _
        calc (h : ℝ) ^ ((1 : ℝ) / d.toReal) * (Nat.floor m : ℝ)
            ≤ (h : ℝ) ^ ((1 : ℝ) / d.toReal) * ((L : ℝ) / (h : ℝ) ^ ((1 : ℝ) / d.toReal)) :=
              mul_le_mul_of_nonneg_left hs_le (le_of_lt hhr_pos)
          _ = (L : ℝ) := mul_div_cancel₀ _ (ne_of_gt hhr_pos)
    have htrial := K.polarized_cubes_trial L U h s hL hU hh1 hhN hs1 hs_fit
    have hcost_bound :
        (s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal ≤
          37 * max ((polaronR d U) ^ (-(2 : ℝ))) (δ ^ ((2 : ℝ) / d.toReal)) := by
      let mx := max ((polaronR d U) ^ (-(2 : ℝ))) (δ ^ ((2 : ℝ) / d.toReal))
      have hmx_R : (polaronR d U) ^ (-(2 : ℝ)) ≤ mx := le_max_left _ _
      have hmx_δ : δ ^ ((2 : ℝ) / d.toReal) ≤ mx := le_max_right _ _
      have hmx_nonneg : 0 ≤ mx := le_trans (by positivity) hmx_R
      by_cases hm1 : m < 1
      · have hfl0 : Nat.floor m = 0 := Nat.floor_eq_zero.mpr hm1
        have hs_eq : s = 1 := by simp [s, hfl0]
        rw [hs_eq]
        simp only [Nat.cast_one, Real.one_rpow, mul_one]
        have hδ_lt3 : δ ^ (-(1 : ℝ) / d.toReal) / 3 < 1 := by
          rcases min_cases (polaronR d U) (δ ^ (-(1 : ℝ) / d.toReal) / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · linarith
          · linarith
        have hδ_pow_ge : (1 : ℝ) / 9 ≤ δ ^ ((2 : ℝ) / d.toReal) := by
          have h1 : δ ^ (-(1 : ℝ) / d.toReal) ≤ 3 := by linarith
          have h2 : (3 : ℝ) ^ (-(2 : ℝ)) ≤ (δ ^ (-(1 : ℝ) / d.toReal)) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
          have h3 : (δ ^ (-(1 : ℝ) / d.toReal)) ^ (-(2 : ℝ)) = δ ^ ((2 : ℝ) / d.toReal) := by
            rw [← Real.rpow_mul (le_of_lt hδ_pos)]
            congr 1; ring
          have h4 : (3 : ℝ) ^ (-(2 : ℝ)) = (1 : ℝ) / 9 := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
          linarith
        have hJ_le1 : exchangeJ U ≤ 1 := by
          have hRd_ge1 : 1 ≤ (polaronR d U) ^ (d.toReal + 2) :=
            Real.one_le_rpow hR_ge1 (by linarith)
          have hprod := exchangeJ_mul_polaronR_pow_d_add_two d hU
          nlinarith
        linarith
      · push Not at hm1
        have hfl_ge1 : 1 ≤ Nat.floor m := Nat.le_floor (by simpa using hm1)
        have hs_eq : s = Nat.floor m := max_eq_right hfl_ge1
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
        have hs_le_m : (s : ℝ) ≤ m := by rw [hs_eq]; exact Nat.floor_le (by linarith)
        have hm_le_2s : m ≤ 2 * (s : ℝ) := by
          have hlt : m < (Nat.floor m : ℝ) + 1 := Nat.lt_floor_add_one m
          have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          rw [hs_eq] at hs_ge1 ⊢
          linarith
        have hs_le_R : (s : ℝ) ≤ polaronR d U := le_trans hs_le_m (min_le_left _ _)
        have hJ_term : exchangeJ U * (s : ℝ) ^ d.toReal ≤ mx := by
          calc exchangeJ U * (s : ℝ) ^ d.toReal
              ≤ exchangeJ U * (polaronR d U) ^ d.toReal :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_of_lt hs_pos) hs_le_R (le_of_lt hd_pos)) (le_of_lt hJ_pos)
            _ = (polaronR d U) ^ (-(2 : ℝ)) := exchangeJ_mul_polaronR_pow_d d hU
            _ ≤ mx := hmx_R
        have hs_neg2 : (s : ℝ) ^ (-(2 : ℝ)) ≤ 36 * mx := by
          have hm_half_le : m / 2 ≤ (s : ℝ) := by linarith
          have hm_pos : 0 < m := by linarith
          have h1 : (s : ℝ) ^ (-(2 : ℝ)) ≤ (m / 2) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hm_half_le (by norm_num)
          have h2 : (m / 2) ^ (-(2 : ℝ)) = 4 * m ^ (-(2 : ℝ)) := by
            rw [Real.div_rpow (le_of_lt hm_pos) (by norm_num)]
            have h2p : (2 : ℝ) ^ (-(2 : ℝ)) = (1 : ℝ) / 4 := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
            rw [h2p]; ring
          have hm_neg2 : m ^ (-(2 : ℝ)) ≤ 9 * mx := by
            dsimp only [m]
            rcases min_cases (polaronR d U) (δ ^ (-(1 : ℝ) / d.toReal) / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]; linarith
            · rw [hmin, Real.div_rpow (by positivity) (by norm_num)]
              have h3p : (3 : ℝ) ^ (-(2 : ℝ)) = (1 : ℝ) / 9 := by
                rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
              have hδ2 : (δ ^ (-(1 : ℝ) / d.toReal)) ^ (-(2 : ℝ)) = δ ^ ((2 : ℝ) / d.toReal) := by
                rw [← Real.rpow_mul (le_of_lt hδ_pos)]
                congr 1; ring
              rw [h3p, hδ2]
              linarith
          linarith
        linarith
    calc M.Y L U h
        ≤ K.C_upper * (h : ℝ) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) := htrial
      _ ≤ K.C_upper * (h : ℝ) *
            (37 * max ((polaronR d U) ^ (-(2 : ℝ))) (δ ^ ((2 : ℝ) / d.toReal))) :=
          mul_le_mul_of_nonneg_left hcost_bound (by positivity [K.hC_upper_pos])
      _ = 37 * K.C_upper * (h : ℝ) *
            max ((polaronR d U) ^ (-(2 : ℝ))) (δ ^ ((2 : ℝ) / d.toReal)) := by ring
  refine ⟨?_, hY_upper⟩
  have hdecomp := K.excess_decomp L U h hL hU hh1 hhN
  have hk0 := K.hk_nonneg L U h
  have hD0 := K.hDex_nonneg L U h
  -- First establish the R^{-2} lower bound: cR * h * R^{-2} ≤ Y_h
  have hR_bound : cR * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) ≤ M.Y L U h := by
    have hdim := K.dimer_plaquette_lower L U h hL hU hR_cross_le hLbox hh1 hhN
    have hJdim := mul_le_mul_of_nonneg_left hdim (le_of_lt hJ_pos)
    have hJRd := exchangeJ_mul_polaronR_pow_d d hU
    have hJRd2 := exchangeJ_mul_polaronR_pow_d_add_two d hU
    have hJdim' : K.c_dim * (polaronR d U) ^ (-(2 : ℝ)) * (h : ℝ) -
        K.C_plaq * K.k_ground L U h ≤ exchangeJ U * K.D_ex_ground L U h := by
      have h1 : exchangeJ U *
          (K.c_dim * (polaronR d U) ^ d.toReal * (h : ℝ) -
            K.C_plaq * (polaronR d U) ^ (d.toReal + 2) * K.k_ground L U h) =
          K.c_dim * (exchangeJ U * (polaronR d U) ^ d.toReal) * (h : ℝ) -
            K.C_plaq * (exchangeJ U * (polaronR d U) ^ (d.toReal + 2)) * K.k_ground L U h := by
        ring
      rw [h1, hJRd, hJRd2, mul_one] at hJdim
      exact hJdim
    by_cases hk_big : K.c_dim / (2 * K.C_plaq) * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) ≤
        K.k_ground L U h
    · have hcR1 : cR ≤ K.c_dim / (2 * K.C_plaq) := min_le_left _ _
      have hnonneg : 0 ≤ (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) := by positivity
      calc cR * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))
          = cR * ((h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) := by ring
        _ ≤ K.c_dim / (2 * K.C_plaq) * ((h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcR1 hnonneg
        _ ≤ K.k_ground L U h := by linarith
        _ ≤ K.k_ground L U h + exchangeJ U * K.D_ex_ground L U h := by
            linarith [mul_nonneg (le_of_lt hJ_pos) hD0]
        _ = M.Y L U h := hdecomp.symm
    · push Not at hk_big
      have hCplaq_k : K.C_plaq * K.k_ground L U h ≤
          (K.c_dim / 2) * (polaronR d U) ^ (-(2 : ℝ)) * (h : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hk_big) (le_of_lt K.hC_plaq_pos)
        have hsimp : K.C_plaq * (K.c_dim / (2 * K.C_plaq) * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) =
            (K.c_dim / 2) * (polaronR d U) ^ (-(2 : ℝ)) * (h : ℝ) := by
          have hne : K.C_plaq ≠ 0 := ne_of_gt K.hC_plaq_pos
          field_simp
        linarith
      have hcR2 : cR ≤ K.c_dim / 2 := min_le_right _ _
      have hnonneg : 0 ≤ (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) := by positivity
      calc cR * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))
          = cR * ((h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) := by ring
        _ ≤ (K.c_dim / 2) * ((h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcR2 hnonneg
        _ ≤ exchangeJ U * K.D_ex_ground L U h := by linarith
        _ ≤ K.k_ground L U h + exchangeJ U * K.D_ex_ground L U h := by linarith
        _ = M.Y L U h := hdecomp.symm
  -- Split h = 1 vs h ≥ 2
  rcases eq_or_lt_of_le hh1 with rfl | hh2
  · -- Case h = 1: δ^{2/d} = L^{-2} ≤ C_box^{-2} R^{-2}
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      have : 4 ≤ L := hL.1
      exact_mod_cast (by omega : 0 < L)
    have hdelta_pow : (holeDensity d L 1) ^ ((2 : ℝ) / d.toReal) = (L : ℝ) ^ (-(2 : ℝ)) := by
      unfold holeDensity torusSites
      simp only [Nat.cast_one, Nat.cast_pow]
      have hLpow : (L : ℝ) ^ d.toNat = (L : ℝ) ^ d.toReal := by
        cases d <;> norm_num [Dim.toNat, Dim.toReal]
      rw [hLpow, one_div, ← Real.rpow_neg (le_of_lt hL_pos), ← Real.rpow_mul (le_of_lt hL_pos)]
      congr 1
      cases d <;> norm_num [Dim.toReal]
    have hL_neg2 : (L : ℝ) ^ (-(2 : ℝ)) ≤ K.C_box ^ (-(2 : ℝ)) * (polaronR d U) ^ (-(2 : ℝ)) := by
      calc (L : ℝ) ^ (-(2 : ℝ))
          ≤ (K.C_box * polaronR d U) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos K.hC_box_pos hR_pos) hLbox (by norm_num)
        _ = K.C_box ^ (-(2 : ℝ)) * (polaronR d U) ^ (-(2 : ℝ)) :=
            Real.mul_rpow (le_of_lt K.hC_box_pos) (le_of_lt hR_pos)
    have hmax_le : max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 1) ^ ((2 : ℝ) / d.toReal)) ≤
        max 1 (K.C_box ^ (-(2 : ℝ))) * (polaronR d U) ^ (-(2 : ℝ)) := by
      rw [hdelta_pow]
      apply max_le
      · exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      · exact le_trans hL_neg2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hc_le : c_d ≤ c_one := min_le_right _ _
    have hmax_pos : 0 < max 1 (K.C_box ^ (-(2 : ℝ))) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc c_d * ((1 : ℕ) : ℝ) *
            max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 1) ^ ((2 : ℝ) / d.toReal))
        ≤ c_one * 1 *
            (max 1 (K.C_box ^ (-(2 : ℝ))) * (polaronR d U) ^ (-(2 : ℝ))) := by
          simp only [Nat.cast_one, mul_one]
          calc c_d * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 1) ^ ((2 : ℝ) / d.toReal))
              ≤ c_one * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 1) ^ ((2 : ℝ) / d.toReal)) :=
                mul_le_mul_of_nonneg_right hc_le (le_trans (by positivity) (le_max_left _ _))
            _ ≤ c_one * (max 1 (K.C_box ^ (-(2 : ℝ))) * (polaronR d U) ^ (-(2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hmax_le (le_of_lt hc_one_pos)
      _ = cR * ((1 : ℕ) : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) := by
          simp only [Nat.cast_one, c_one]
          have hne : max 1 (K.C_box ^ (-(2 : ℝ))) ≠ 0 := ne_of_gt hmax_pos
          field_simp
      _ ≤ M.Y L U 1 := hR_bound
  · -- Case h ≥ 2: combine R^{-2} bound with Lemma 2.1 density bound
    have hdelta_bound : K.c_excl * (h : ℝ) * (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) ≤ M.Y L U h := by
      have hexcl := K.exclusion_density_bound L U h hL hU hh2 hhN
      linarith [mul_nonneg (le_of_lt hJ_pos) hD0]
    have hc1 : c_d ≤ cR := le_trans (min_le_left _ _) (min_le_left _ _)
    have hc2 : c_d ≤ K.c_excl := le_trans (min_le_left _ _) (min_le_right _ _)
    rcases le_total ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) with hle | hge
    · rw [max_eq_right hle]
      have hnonneg : 0 ≤ (h : ℝ) * (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) := by
        unfold holeDensity; positivity
      calc c_d * (h : ℝ) * (holeDensity d L h) ^ ((2 : ℝ) / d.toReal)
          = c_d * ((h : ℝ) * (holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) := by ring
        _ ≤ K.c_excl * ((h : ℝ) * (holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) :=
            mul_le_mul_of_nonneg_right hc2 hnonneg
        _ ≤ M.Y L U h := by linarith
    · rw [max_eq_left hge]
      have hnonneg : 0 ≤ (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) := by positivity
      calc c_d * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))
          = c_d * ((h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) := by ring
        _ ≤ cR * ((h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hc1 hnonneg
        _ ≤ M.Y L U h := by linarith

/-- Proposition 4.3: Per-hole comparison bounds `T_h - G ≥ b_h - C h U^{-2/(d+1)}` and
`E_h - E_0 ≤ b_h + C h U^{-2/(d+1)}` via optimal localization scale `ℓ = ⌈U^{1/(d+1)}⌉`. -/
theorem prop_4_3_sparse
    {d : Dim} (M : HubbardTheory d) (R : LocalRotationInputs M) :
    ∃ (U₀ C_d : ℝ), 1 ≤ U₀ ∧ 0 < C_d ∧
      ∀ (L : ℕ) (U : ℝ) (h : ℕ),
        IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        shiftB (M.F L U h) (M.F L U 0) U h - C_d * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤
          M.T L U h - M.G L U ∧
        M.E L U h - M.E L U 0 ≤
          shiftB (M.F L U h) (M.F L U 0) U h + C_d * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  refine ⟨R.U_rot, 14 * R.C_loc, R.hU_rot_pos, by positivity [R.hC_loc_pos], ?_⟩
  intro L U h hL hU hh1 hhN
  have hU_ge1 : 1 ≤ U := le_trans R.hU_rot_pos hU
  have hU_pos : 0 < U := by linarith
  have hopt := sec_4_3_sparse_scale_opt d U hU_ge1
  let ell : ℝ := ((Nat.ceil (U ^ ((1 : ℝ) / (d.toReal + 1))) : ℕ) : ℝ)
  have hell1 : 1 ≤ ell := hopt.1
  have hbound : ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U ≤
      14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) := hopt.2
  have hbound_no1 : ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 ≤
      14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    have : 0 ≤ 1 / U := by positivity
    linarith
  have hT := R.localized_lower_T L U h ell hL hU hh1 hhN hell1
  have hE := R.localized_upper_E L U h ell hL hU hh1 hhN hell1
  have hCh_nonneg : 0 ≤ R.C_loc * (h : ℝ) := by positivity [R.hC_loc_pos]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hbound_no1 hCh_nonneg
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hbound hCh_nonneg
    linarith

/-- Proposition 5.1: Charge-sector lower bound `E_h ≥ T_h - C_d h / U` uniformly in `L` and `h`. -/
theorem prop_5_1_winding
    {d : Dim} (M : HubbardTheory d) (R : LocalRotationInputs M) (W : WindingExpansionInputs M) :
    ∃ (U₀ C_d : ℝ), 1 ≤ U₀ ∧ 0 < C_d ∧
      ∀ (L : ℕ) (U : ℝ) (h : ℕ),
        IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        M.T L U h - C_d * (h : ℝ) / U ≤ M.E L U h := by
  let U₀ : ℝ := max (max R.U_rot W.U_wind) (4 * R.C_adj + 4 * W.C_wind)
  have hU₀_ge1 : 1 ≤ U₀ := le_trans R.hU_rot_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨U₀, W.C_wind, hU₀_ge1, W.hC_wind_pos, ?_⟩
  intro L U h hL hU hh1 hhN
  have hU_rot : R.U_rot ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hU_wind : W.U_wind ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hU_lo : 4 * R.C_adj + 4 * W.C_wind ≤ U := le_trans (le_max_right _ _) hU
  have hU_ge1 : 1 ≤ U := le_trans hU₀_ge1 hU
  apply W.partition_beta_limit L U h (M.T L U h - W.C_wind * (h : ℝ) / U) hL hU_wind hh1 hhN
  intro p q hpN hqN hpq
  apply sec_5_winding_exponent_min (M.T L U) U R.C_adj W.C_wind h p q
    (le_of_lt R.hC_adj_pos) (le_of_lt W.hC_wind_pos) hU_lo hU_ge1
  · intro j hj
    have hjN : j < torusSites d L := lt_of_lt_of_le hj (max_le hhN hpN)
    exact R.adjacent_tag_step L U j hL hU_rot hjN
  · exact hpq

/-- Theorem 1.2 (uniform comparison): For sufficiently large `U`, every even `L ≥ 4`, and every
`1 ≤ h ≤ N`, `|X_h - Y_h| ≤ C_d h U^{-2 / (d + 1)}`. -/
theorem theorem_1_2_uniform_comparison
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
    ∃ (U₀ C_d : ℝ), 0 < U₀ ∧ 0 < C_d ∧
      ∀ (L : ℕ) (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        |M.X L U h - M.Y L U h| ≤ C_d * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  obtain ⟨U₁, C₁, hU₁, hC₁, hsparse⟩ := prop_4_3_sparse M I.rotation
  obtain ⟨U₂, C₂, hU₂, hC₂, hwind⟩ := prop_5_1_winding M I.rotation I.winding
  let U_grover : ℝ := 4 * (1 + Real.sqrt 2) * d.toReal + 1
  let U₀ : ℝ := max (max U₁ U₂) U_grover
  have hU₀_ge1 : 1 ≤ U₀ := le_trans hU₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨U₀, C₁ + C₂, by linarith, by linarith, ?_⟩
  intro L U h hL hU hh1 hhN
  have hU_ge1 : 1 ≤ U := le_trans hU₀_ge1 hU
  have hU_pos : 0 < U := by linarith
  have hU_1 : U₁ ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hU_2 : U₂ ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hU_g : 4 * (1 + Real.sqrt 2) * d.toReal < U := by
    have : U_grover ≤ U := le_trans (le_max_right _ _) hU
    linarith
  have hGE0 : M.G L U = M.E L U 0 := I.grover.half_filled_bottom L U hL hU_g
  have ⟨hT_lo, hE_hi⟩ := hsparse L U h hL hU_1 hh1 hhN
  have hE_lo := hwind L U h hL hU_2 hh1 hhN
  have hinv_le : 1 / U ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hU_ge1
    cases d <;> norm_num [Dim.toReal]
  have hC2_err : C₂ * (h : ℝ) / U ≤ C₂ * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    rw [div_eq_mul_inv, mul_assoc, ← one_div]
    calc C₂ * ((h : ℝ) * (1 / U))
        = (C₂ * (h : ℝ)) * (1 / U) := by ring
      _ ≤ (C₂ * (h : ℝ)) * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hdiff : M.X L U h - M.Y L U h = (M.E L U h - M.E L U 0) - shiftB (M.F L U h) (M.F L U 0) U h :=
    excessX_sub_excessY d (M.E L U h) (M.E L U 0) (M.F L U h) (M.F L U 0) U h
  rw [hdiff, abs_le]
  have hC2_pow_nonneg : 0 ≤ C₂ * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by positivity
  constructor <;> linarith

/-- Theorem 1.2 (crossover bounds): For sufficiently large `U`, even `L ≥ C'_d R`, and every
`1 ≤ h ≤ N`, both `Z_h = X_h` and `Z_h = Y_h` obey
`c_d max(R^{-2}, δ^{2/d}) ≤ Z_h / h ≤ C_d max(R^{-2}, δ^{2/d})`. -/
theorem theorem_1_2_crossover_bounds
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
    ∃ (U₀ C'_d c_d C_d : ℝ), 0 < U₀ ∧ 0 < C'_d ∧ 0 < c_d ∧ 0 < C_d ∧
      ∀ (m : Model) (L : ℕ) (U : ℝ) (h : ℕ),
        IsEvenTorusSize L → U₀ ≤ U → C'_d * polaronR d U ≤ (L : ℝ) →
        1 ≤ h → h ≤ torusSites d L →
        c_d * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) ≤
          M.Z m L U h / (h : ℝ) ∧
        M.Z m L U h / (h : ℝ) ≤
          C_d * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) := by
  obtain ⟨R₀, C_box, c_y, C_y, hR₀, hC_box, hc_y, hC_y, hcross⟩ := prop_3_2_crossover M I.kinetic
  obtain ⟨U_cmp, C_cmp, hU_cmp, hC_cmp, hcmp⟩ := theorem_1_2_uniform_comparison M I
  obtain ⟨U_dom, hU_dom1, hdom⟩ := sec_5_error_dominance_over_R d (c_y / (2 * C_cmp)) (by positivity)
  let U_R : ℝ := 4 * R₀ ^ (d.toReal + 2)
  let U₀ : ℝ := max (max U_cmp U_dom) U_R
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le hU_cmp (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨U₀, C_box, c_y / 2, C_y + c_y / 2, hU₀_pos, hC_box, by linarith, by linarith, ?_⟩
  intro m L U h hL hU hLbox hh1 hhN
  have hU_pos : 0 < U := lt_of_lt_of_le hU₀_pos hU
  have hU_c : U_cmp ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hU_d : U_dom ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hU_r : U_R ≤ U := le_trans (le_max_right _ _) hU
  have hR_ge : R₀ ≤ polaronR d U := polaronR_ge_of_U_ge d hR₀ hU_r
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hh1)
  have ⟨hY_lo, hY_hi⟩ := hcross L U h hL hU_pos hR_ge hLbox hh1 hhN
  let mx : ℝ := max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal))
  have hmx_ge : (polaronR d U) ^ (-(2 : ℝ)) ≤ mx := le_max_left _ _
  have hmx_nonneg : 0 ≤ mx := le_trans (by positivity [polaronR_pos d hU_pos]) hmx_ge
  have hY_div_lo : c_y * mx ≤ M.Y L U h / (h : ℝ) := by
    rw [le_div_iff₀ hh_pos]
    linarith
  have hY_div_hi : M.Y L U h / (h : ℝ) ≤ C_y * mx := by
    rw [div_le_iff₀ hh_pos]
    linarith
  cases m with
  | tJ =>
    change (c_y / 2) * mx ≤ M.Y L U h / (h : ℝ) ∧ M.Y L U h / (h : ℝ) ≤ (C_y + c_y / 2) * mx
    constructor <;> nlinarith
  | hubbard =>
    change (c_y / 2) * mx ≤ M.X L U h / (h : ℝ) ∧ M.X L U h / (h : ℝ) ≤ (C_y + c_y / 2) * mx
    have habs := hcmp L U h hL hU_c hh1 hhN
    have hdomU := hdom U hU_d
    have herr_div : |M.X L U h / (h : ℝ) - M.Y L U h / (h : ℝ)| ≤ (c_y / 2) * mx := by
      have hsub : M.X L U h / (h : ℝ) - M.Y L U h / (h : ℝ) = (M.X L U h - M.Y L U h) / (h : ℝ) := by
        ring
      rw [hsub, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      have h1 : C_cmp * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ (c_y / 2) * (polaronR d U) ^ (-(2 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hdomU (le_of_lt hC_cmp)
        have hsimp : C_cmp * (c_y / (2 * C_cmp) * (polaronR d U) ^ (-(2 : ℝ))) =
            (c_y / 2) * (polaronR d U) ^ (-(2 : ℝ)) := by
          have hne : C_cmp ≠ 0 := ne_of_gt hC_cmp
          field_simp
        linarith
      have h2 : (c_y / 2) * (polaronR d U) ^ (-(2 : ℝ)) ≤ (c_y / 2) * mx :=
        mul_le_mul_of_nonneg_left hmx_ge (by linarith)
      calc |M.X L U h - M.Y L U h|
          ≤ C_cmp * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := habs
        _ = (C_cmp * U ^ (-(2 : ℝ) / (d.toReal + 1))) * (h : ℝ) := by ring
        _ ≤ ((c_y / 2) * mx) * (h : ℝ) := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hh_pos)
    have hbounds := abs_le.mp herr_div
    constructor <;> linarith

end HubbardCoexistence.Proofs
