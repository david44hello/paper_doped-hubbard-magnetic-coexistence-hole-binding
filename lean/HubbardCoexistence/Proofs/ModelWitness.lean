-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.SpinCore
public import HubbardCoexistence.Defs.Inputs
import HubbardCoexistence.Proofs.AnalyticCores
import HubbardCoexistence.Proofs.MainTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HubbardCoexistence.Proofs

/-- Helper: concrete `SpinStateTheory d` modeled on `ℝ` (interpreting a state by its bond singlet
sum `x ∈ ℝ`), used solely to witness consistency of the abstract `PaperInputs` hypothesis record. -/
private noncomputable def witnessSpin (d : Dim) : SpinStateTheory d where
  SpinState := ℝ
  mix p x y := p * x + (1 - p) * y
  IsTranslationInvariant _ := True
  IsSaturated x := x = 0
  bondSingletSum x := x
  eval x _ := x
  eval_mix _ _ _ _ _ _ := rfl
  eval_ext _ _ h := h 0
  zero_singlet_implies_saturated _ _ h := h

/-- Helper: `rpow` step bound `0 ≤ (j + 1) * ((j + 1)/N)^(2/d) - j * (j/N)^(2/d) ≤ 3`
when `j < N`. -/
private lemma witness_delta_step_bound (d : Dim) (j N : ℕ) (hN : 0 < N) (hjN : j < N) :
    0 ≤ ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) -
        (j : ℝ) * ((j : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) ∧
    ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) -
        (j : ℝ) * ((j : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) ≤ 3 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hj1_le_N : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
  have hfrac_le1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj1_le_N
  have hj_le_j1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hd_pos : 0 < (2 : ℝ) / d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hpow_mono : ((j : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) ≤
      (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hj_le_j1 (le_of_lt hN_pos))
      (le_of_lt hd_pos)
  constructor
  · have h1 : (j : ℝ) * ((j : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) ≤
        ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / d.toReal) :=
      mul_le_mul hj_le_j1 hpow_mono (by positivity) (by positivity)
    linarith
  · cases d with
    | d2 =>
      have hexp : (2 : ℝ) / Dim.d2.toReal = 1 := by norm_num [Dim.toReal]
      rw [hexp, Real.rpow_one, Real.rpow_one]
      have hdiff : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) -
          (j : ℝ) * ((j : ℝ) / (N : ℝ)) = (2 * (j : ℝ) + 1) / (N : ℝ) := by
        push_cast; ring
      rw [hdiff, div_le_iff₀ hN_pos]
      have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
      linarith
    | d3 =>
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      let t : ℝ := (j : ℝ) / ((j + 1 : ℕ) : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hj1_pos).mpr hj_le_j1
      have hexp : (2 : ℝ) / Dim.d3.toReal = 2 / 3 := by norm_num [Dim.toReal]
      rw [hexp]
      have hpow_le1 : (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (by positivity) hfrac_le1 (by norm_num)
      have ht_pow : t ≤ t ^ ((2 : ℝ) / 3) := by
        rcases eq_or_lt_of_le ht0 with h0 | hpos
        · rw [← h0]; norm_num
        · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
            _ ≤ t ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge hpos ht1 (by norm_num)
      have hratio : ((j : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) =
          t ^ ((2 : ℝ) / 3) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) := by
        have hmul : (j : ℝ) / (N : ℝ) = t * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          dsimp only [t]; field_simp
        rw [hmul, Real.mul_rpow ht0 (by positivity)]
      rw [hratio]
      have hfac : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) -
          (j : ℝ) * (t ^ ((2 : ℝ) / 3) * (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3)) =
          (((j + 1 : ℕ) : ℝ) * (1 - t * t ^ ((2 : ℝ) / 3))) *
            (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) := by
        have hj_eq : (j : ℝ) = ((j + 1 : ℕ) : ℝ) * t := by dsimp only [t]; field_simp
        conv_lhs => rhs; rw [hj_eq]
        ring
      rw [hfac]
      have hbrack : ((j + 1 : ℕ) : ℝ) * (1 - t * t ^ ((2 : ℝ) / 3)) ≤ 2 := by
        have ht2 : t ^ 2 ≤ t * t ^ ((2 : ℝ) / 3) := by nlinarith
        have h1mt : ((j + 1 : ℕ) : ℝ) * (1 - t) = 1 := by
          dsimp only [t]; push_cast; field_simp; ring
        have hle : 1 - t * t ^ ((2 : ℝ) / 3) ≤ (1 - t) * (1 + t) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hj1_pos)
        calc ((j + 1 : ℕ) : ℝ) * (1 - t * t ^ ((2 : ℝ) / 3))
            ≤ ((j + 1 : ℕ) : ℝ) * ((1 - t) * (1 + t)) := hmul
          _ = (((j + 1 : ℕ) : ℝ) * (1 - t)) * (1 + t) := by ring
          _ = 1 + t := by rw [h1mt, one_mul]
          _ ≤ 2 := by linarith
      have hbrack_nonneg : 0 ≤ ((j + 1 : ℕ) : ℝ) * (1 - t * t ^ ((2 : ℝ) / 3)) := by
        have ht_le1 : t ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
        have : t * t ^ ((2 : ℝ) / 3) ≤ 1 := by nlinarith
        exact mul_nonneg (le_of_lt hj1_pos) (by linarith)
      calc (((j + 1 : ℕ) : ℝ) * (1 - t * t ^ ((2 : ℝ) / 3))) *
              (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3)
          ≤ 2 * 1 := mul_le_mul hbrack hpow_le1 (by positivity) (by norm_num)
        _ ≤ 3 := by norm_num

/-- Consistency check for the abstract hypothesis record, parametrized on the existence of the
first positive zeros of `J_0` and `J_1` (supplied by `BesselBinding`) and the positivity/optimality
of `optimalEnergy` (supplied by `sec_6_2_ball_energy_unique_min`). -/
theorem hubbard_theory_nonvacuous_of (d : Dim)
    (hzeros2d :
      ∃ j01 j11 : ℝ, 0 < j01 ∧ 0 < j11 ∧
        (∀ x : ℝ, 0 ≤ x → x < j01 → 0 < besselJ 0 x) ∧ besselJ 0 j01 = 0 ∧
        besselJ 1 j11 = 0 ∧ (∀ y : ℝ, 0 < y → besselJ 1 y = 0 → j11 ≤ y))
    (hball_min : ∀ (lam : ℝ), 0 < lam →
      0 < optimalEnergy d lam 1 1 ∧
      ∀ r : ℝ, 0 < r → optimalEnergy d lam 1 1 ≤ ballEnergy d lam 1 1 r) :
    ∃ (M : HubbardTheory d),
      (∀ (m : Model) (L : ℕ) (U : ℝ) (h : ℕ), Nonempty (M.GroundState m L U h)) ∧
      (∀ (m : Model) (L : ℕ) (U lam : ℝ), Nonempty (M.PinnedGroundState m L U lam)) ∧
      Nonempty (PaperInputs M) := by
  obtain ⟨j01, j11, hj01_pos, hj11_pos, hj01_lt_pos, hj01_zero, hj11_zero, hj11_min⟩ := hzeros2d
  let lam1 : ℝ := match d with | .d2 => j01 ^ 2 | .d3 => Real.pi ^ 2
  let lam2 : ℝ := match d with | .d2 => j11 ^ 2 | .d3 => 1
  have hlam1_pos : 0 < lam1 := by
    cases d
    · exact sq_pos_of_pos hj01_pos
    · exact sq_pos_of_pos Real.pi_pos
  have hlam2_pos : 0 < lam2 := by
    cases d
    · exact sq_pos_of_pos hj11_pos
    · norm_num [lam2]
  let C1 : ℝ := optimalEnergy d lam1 1 1
  let C2 : ℝ := optimalEnergy d (lam1 + lam2) 1 1
  have hC1_opt := hball_min lam1 hlam1_pos
  have hC2_opt := hball_min (lam1 + lam2) (by linarith)
  have hC1_pos : 0 < C1 := hC1_opt.1
  have hC2_pos : 0 < C2 := hC2_opt.1
  let Y0 : ℕ → ℝ → ℕ → ℝ := fun L U h =>
    if h = 0 then 0
    else if h = 1 then C1 * (polaronR d U) ^ (-(2 : ℝ))
    else if h = 2 then C2 * (polaronR d U) ^ (-(2 : ℝ)) + (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)
    else (h : ℝ) * ((polaronR d U) ^ (-(2 : ℝ)) + (holeDensity d L h) ^ ((2 : ℝ) / d.toReal))
  let M : HubbardTheory d := {
    a := 1
    ha_pos := zero_lt_one
    lam1 := lam1
    lam2 := lam2
    omega_d := 1
    hlam1_pos := hlam1_pos
    hlam2_pos := hlam2_pos
    homega_pos := zero_lt_one
    E := fun L U h => (h : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U h
    E_plus1 := fun L U => (1 : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U 1
    G := fun _ _ => 0
    F := fun L U h => -2 * d.toReal * (h : ℝ) + Y0 L U h
    T := fun L U m => (m : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U m
    hT0 := fun L U => by simp [Y0]
    spin := witnessSpin d
    GroundState := fun _ _ _ _ => PUnit
    avgSpin := fun _ L U h _ => 1 - holeDensity d L h * (polaronR d U) ^ d.toReal / 2
    PinnedGroundState := fun _ _ _ _ => PUnit
    pinnedVacancyL1Err := fun _ _ _ _ _ _ => 0
    pinnedDeficitL1Err := fun _ _ _ _ _ _ => 0
    pinnedTotalSpinSq := fun _ _ _ _ _ => 1 / 4
  }
  have hMY : ∀ L U h, M.Y L U h = Y0 L U h := by
    intro L U h
    change (-2 * d.toReal * (h : ℝ) + Y0 L U h) - (-2 * d.toReal * ((0 : ℕ) : ℝ) + Y0 L U 0) +
      2 * d.toReal * (h : ℝ) = Y0 L U h
    simp [Y0]
  have hMX : ∀ L U h, M.X L U h = Y0 L U h := by
    intro L U h
    change ((h : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U h) -
      (((0 : ℕ) : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U 0) -
      (h : ℝ) * (U / 2 - 2 * d.toReal) = Y0 L U h
    simp [Y0]
  have hY0_nonneg : ∀ L U h, 0 < U → 0 ≤ Y0 L U h := by
    intro L U h hU
    have hR := polaronR_pos d hU
    dsimp only [Y0]
    split_ifs
    · exact le_refl 0
    · positivity
    · have hδ : 0 ≤ holeDensity d L 2 := by unfold holeDensity; positivity
      positivity
    · have hδ : 0 ≤ holeDensity d L h := by unfold holeDensity; positivity
      positivity
  have hR_le_trial : ∀ (U : ℝ) (s : ℕ), 0 < U → 1 ≤ s →
      (polaronR d U) ^ (-(2 : ℝ)) ≤ (s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal := by
    intro U s hU hs1
    have hR := polaronR_pos d hU
    have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
    have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
    rcases le_total (s : ℝ) (polaronR d U) with hle | hge
    · have h1 : (polaronR d U) ^ (-(2 : ℝ)) ≤ (s : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs_pos hle (by norm_num)
      linarith [mul_nonneg (le_of_lt hJ) (Real.rpow_nonneg (le_of_lt hs_pos) d.toReal)]
    · have h1 : (polaronR d U) ^ (-(2 : ℝ)) ≤ exchangeJ U * (s : ℝ) ^ d.toReal := by
        rw [← exchangeJ_mul_polaronR_pow_d d hU]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_of_lt hR) hge (le_of_lt hd_pos)) (le_of_lt hJ)
      linarith [Real.rpow_nonneg (le_of_lt hs_pos) (-(2 : ℝ))]
  have hδ_le_trial : ∀ (L h s : ℕ), IsEvenTorusSize L → 1 ≤ h → 1 ≤ s →
      ((h : ℝ) ^ ((1 : ℝ) / d.toReal)) * (s : ℝ) ≤ (L : ℝ) →
      (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) ≤ (s : ℝ) ^ (-(2 : ℝ)) := by
    intro L h s hL hh1 hs1 hsfit
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hh1)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      have : 4 ≤ L := hL.1; exact_mod_cast (by omega : 0 < L)
    have hLd_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toReal := by
      unfold torusSites; rw [Nat.cast_pow]; cases d <;> norm_num [Dim.toNat, Dim.toReal]
    have hs_le : (s : ℝ) ≤ (L : ℝ) / (h : ℝ) ^ ((1 : ℝ) / d.toReal) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hh_pos _)]
      linarith
    have hpow : ((L : ℝ) / (h : ℝ) ^ ((1 : ℝ) / d.toReal)) ^ (-(2 : ℝ)) ≤ (s : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs_pos hs_le (by norm_num)
    have heq : (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) =
        ((L : ℝ) / (h : ℝ) ^ ((1 : ℝ) / d.toReal)) ^ (-(2 : ℝ)) := by
      unfold holeDensity
      rw [hLd_eq, Real.div_rpow (le_of_lt hh_pos) (by positivity),
          Real.div_rpow (le_of_lt hL_pos) (by positivity),
          ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_mul (le_of_lt hh_pos)]
      have h1 : d.toReal * ((2 : ℝ) / d.toReal) = 2 := by
        cases d <;> norm_num [Dim.toReal]
      have h2 : (1 : ℝ) / d.toReal * -(2 : ℝ) = -((2 : ℝ) / d.toReal) := by ring
      rw [h1, h2, Real.rpow_neg (le_of_lt hh_pos), Real.rpow_neg (le_of_lt hL_pos)]
      rw [div_eq_mul_inv ((L : ℝ) ^ (2 : ℝ))⁻¹, inv_inv, mul_comm, div_eq_mul_inv]
    rwa [heq]
  refine ⟨M, fun _ _ _ _ => ⟨PUnit.unit⟩, fun _ _ _ _ => ⟨PUnit.unit⟩, ⟨?_⟩⟩
  refine {
    grover := {
      half_filled_bottom := fun L U _ _ => by change (0 : ℝ) = _ ; simp [M, Y0]
    }
    kinetic := {
      k_ground := fun L U h => max 0 (Y0 L U h)
      D_ex_ground := fun _ _ _ => 0
      hk_nonneg := fun _ _ _ => le_max_left _ _
      hDex_nonneg := fun _ _ _ => le_refl 0
      excess_decomp := fun L U h _ hU _ _ => by
        rw [hMY, mul_zero, add_zero, max_eq_right (hY0_nonneg L U h hU)]
      c_excl := 1 / 2
      hc_excl_pos := by norm_num
      exclusion_density_bound := fun L U h _ hU hh2 _ => by
        rw [max_eq_right (hY0_nonneg L U h hU)]
        have hR := polaronR_pos d hU
        have hδ : 0 ≤ holeDensity d L h := by unfold holeDensity; positivity
        dsimp only [Y0]
        rcases eq_or_lt_of_le hh2 with rfl | hh3
        · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat]
          have h1 : (1 : ℝ) / 2 * 2 * (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal) =
              (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal) := by ring
          linarith [mul_nonneg (le_of_lt hC2_pos) (Real.rpow_nonneg (le_of_lt hR) (-(2 : ℝ)))]
        · have hne0 : h ≠ 0 := by omega
          have hne1 : h ≠ 1 := by omega
          have hne2 : h ≠ 2 := by omega
          simp only [hne0, hne1, hne2, ↓reduceIte]
          have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := by positivity
          have hR_nonneg : 0 ≤ (polaronR d U) ^ (-(2 : ℝ)) := by positivity
          have hδ_nonneg : 0 ≤ (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) := by positivity
          nlinarith
      R_cross := 1
      C_box := 1
      c_dim := min 1 (min C1 (C2 / 2))
      C_plaq := 1
      hR_cross_pos := zero_lt_one
      hC_box_pos := zero_lt_one
      hc_dim_pos := lt_min zero_lt_one (lt_min hC1_pos (by linarith))
      hC_plaq_pos := zero_lt_one
      dimer_plaquette_lower := fun L U h _ hU _ _ hh1 _ => by
        rw [max_eq_right (hY0_nonneg L U h hU)]
        have hR := polaronR_pos d hU
        have hR_pow_pos : 0 < (polaronR d U) ^ (d.toReal + 2) := Real.rpow_pos_of_pos hR _
        have hsplit : (polaronR d U) ^ (d.toReal + 2) * (polaronR d U) ^ (-(2 : ℝ)) =
            (polaronR d U) ^ d.toReal := by
          rw [← Real.rpow_add hR]; congr 1; ring
        have hc1 : min 1 (min C1 (C2 / 2)) ≤ 1 := min_le_left _ _
        have hc2 : min 1 (min C1 (C2 / 2)) ≤ C1 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hc3 : min 1 (min C1 (C2 / 2)) ≤ C2 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hY_lo : min 1 (min C1 (C2 / 2)) * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)) ≤ Y0 L U h := by
          dsimp only [Y0]
          have hne0 : h ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          split_ifs with h1 h2
          · subst h1; simp only [Nat.cast_one, mul_one]
            exact mul_le_mul_of_nonneg_right hc2 (by positivity)
          · subst h2; simp only [Nat.cast_ofNat]
            have hδ : 0 ≤ (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal) := by
              unfold holeDensity; positivity
            have hmul : min 1 (min C1 (C2 / 2)) * 2 ≤ C2 := by linarith
            have := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (le_of_lt hR) (-(2 : ℝ)))
            linarith
          · have hδ : 0 ≤ (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) := by
              unfold holeDensity; positivity
            have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)))
            nlinarith
        have hmul := mul_le_mul_of_nonneg_left hY_lo (le_of_lt hR_pow_pos)
        have hrew : (polaronR d U) ^ (d.toReal + 2) *
            (min 1 (min C1 (C2 / 2)) * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ))) =
            min 1 (min C1 (C2 / 2)) * (polaronR d U) ^ d.toReal * (h : ℝ) := by
          calc (polaronR d U) ^ (d.toReal + 2) *
                (min 1 (min C1 (C2 / 2)) * (h : ℝ) * (polaronR d U) ^ (-(2 : ℝ)))
              = min 1 (min C1 (C2 / 2)) *
                  ((polaronR d U) ^ (d.toReal + 2) * (polaronR d U) ^ (-(2 : ℝ))) * (h : ℝ) := by ring
            _ = min 1 (min C1 (C2 / 2)) * (polaronR d U) ^ d.toReal * (h : ℝ) := by rw [hsplit]
        linarith
      C_upper := max 2 (max C1 C2)
      hC_upper_pos := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      polarized_cubes_trial := fun L U h s hL hU hh1 _ hs1 hsfit => by
        rw [hMY]
        have hR_tr := hR_le_trial U s hU hs1
        have hδ_tr := hδ_le_trial L h s hL hh1 hs1 hsfit
        have hJ_nonneg : 0 ≤ exchangeJ U * (s : ℝ) ^ d.toReal := by
          unfold exchangeJ; positivity
        have htr_nonneg : 0 ≤ (s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal := by
          positivity
        have hδ_tr2 : (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) ≤
            (s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal := by linarith
        have hC2_le : C2 ≤ max 2 (max C1 C2) := le_trans (le_max_right _ _) (le_max_right _ _)
        have hC1_le : C1 ≤ max 2 (max C1 C2) := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2_le : (2 : ℝ) ≤ max 2 (max C1 C2) := le_max_left _ _
        dsimp only [Y0]
        have hne0 : h ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        split_ifs with h1 h2
        · subst h1; simp only [Nat.cast_one, mul_one]
          calc C1 * (polaronR d U) ^ (-(2 : ℝ))
              ≤ C1 * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) :=
                mul_le_mul_of_nonneg_left hR_tr (le_of_lt hC1_pos)
            _ ≤ max 2 (max C1 C2) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) :=
                mul_le_mul_of_nonneg_right hC1_le htr_nonneg
        · subst h2; simp only [Nat.cast_ofNat]
          have h1 : C2 * (polaronR d U) ^ (-(2 : ℝ)) ≤
              C2 * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) :=
            mul_le_mul_of_nonneg_left hR_tr (le_of_lt hC2_pos)
          have hsum : C2 + 1 ≤ max 2 (max C1 C2) * 2 := by linarith
          calc C2 * (polaronR d U) ^ (-(2 : ℝ)) + (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)
              ≤ (C2 + 1) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) := by linarith
            _ ≤ (max 2 (max C1 C2) * 2) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) :=
                mul_le_mul_of_nonneg_right hsum htr_nonneg
        · have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := by positivity
          calc (h : ℝ) * ((polaronR d U) ^ (-(2 : ℝ)) + (holeDensity d L h) ^ ((2 : ℝ) / d.toReal))
              ≤ (h : ℝ) * (2 * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal)) :=
                mul_le_mul_of_nonneg_left (by linarith) hh_nonneg
            _ = 2 * (h : ℝ) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) := by ring
            _ ≤ max 2 (max C1 C2) * (h : ℝ) *
                  ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal) := by
                have := mul_le_mul_of_nonneg_right h2_le (mul_nonneg hh_nonneg htr_nonneg)
                linarith
    }
    rotation := {
      U_rot := 4
      C_adj := 2 * d.toReal + C1 + C2 + 10
      C_loc := 1
      hU_rot_pos := by norm_num
      hC_adj_pos := by cases d <;> norm_num [Dim.toReal] <;> linarith
      hC_loc_pos := zero_lt_one
      adjacent_tag_step := fun L U j hL hU hjN => by
        have hU_pos : 0 < U := by linarith
        have hR_ge1 : 1 ≤ polaronR d U := by
          apply polaronR_ge_of_U_ge d zero_lt_one
          simpa using hU
        have hR_pos : 0 < polaronR d U := by linarith
        have hRneg2_le1 : (polaronR d U) ^ (-(2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hR_ge1 (by norm_num)
        have hRneg2_nonneg : 0 ≤ (polaronR d U) ^ (-(2 : ℝ)) := by positivity
        have hN_pos : 0 < torusSites d L := by
          unfold torusSites
          have h4 : 4 ≤ L := hL.1
          have hpow : 4 ^ d.toNat ≤ L ^ d.toNat := Nat.pow_le_pow_left h4 _
          cases d <;> simp only [Dim.toNat] at hpow ⊢ <;> omega
        have hstep := witness_delta_step_bound d j (torusSites d L) hN_pos hjN
        have hδ_le1 : ∀ k : ℕ, k ≤ torusSites d L → (holeDensity d L k) ^ ((2 : ℝ) / d.toReal) ≤ 1 := by
          intro k hk
          unfold holeDensity
          apply Real.rpow_le_one (by positivity)
          · rw [div_le_one (by exact_mod_cast hN_pos)]; exact_mod_cast hk
          · cases d <;> norm_num [Dim.toReal]
        have hδ_nonneg : ∀ k : ℕ, 0 ≤ (holeDensity d L k) ^ ((2 : ℝ) / d.toReal) := by
          intro k; unfold holeDensity; positivity
        have hdiff_eq : M.T L U (j + 1) - M.T L U j - U / 2 =
            -2 * d.toReal + (Y0 L U (j + 1) - Y0 L U j) := by
          change (((j + 1 : ℕ) : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U (j + 1)) -
            ((j : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U j) - U / 2 = _
          push_cast; ring
        rw [hdiff_eq, abs_le]
        have hY_diff : |Y0 L U (j + 1) - Y0 L U j| ≤ C1 + C2 + 10 := by
          have hY_j0 : j = 0 → |Y0 L U (j + 1) - Y0 L U j| ≤ C1 + C2 + 10 := by
            intro hj0; subst hj0; simp only [Y0, Nat.zero_add, one_ne_zero, ↓reduceIte, sub_zero]
            rw [abs_of_nonneg (by positivity)]; nlinarith
          have hY_j1 : j = 1 → |Y0 L U (j + 1) - Y0 L U j| ≤ C1 + C2 + 10 := by
            intro hj1; subst hj1; simp only [Y0, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte,
              Nat.reduceEqDiff, one_ne_zero]
            have h2N : 2 ≤ torusSites d L := by omega
            have hd2 := hδ_le1 2 h2N
            have hd2_0 := hδ_nonneg 2
            rw [abs_le]; constructor <;> nlinarith
          have hY_j2 : j = 2 → |Y0 L U (j + 1) - Y0 L U j| ≤ C1 + C2 + 10 := by
            intro hj2; subst hj2
            simp only [Y0, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
              Nat.cast_ofNat]
            have h2N : 2 ≤ torusSites d L := by omega
            have h3N : 3 ≤ torusSites d L := by omega
            have hd2 := hδ_le1 2 h2N
            have hd3 := hδ_le1 3 h3N
            have hd2_0 := hδ_nonneg 2
            have hd3_0 := hδ_nonneg 3
            rw [abs_le]; constructor <;> nlinarith
          by_cases h0 : j = 0
          · exact hY_j0 h0
          · by_cases h1 : j = 1
            · exact hY_j1 h1
            · by_cases h2 : j = 2
              · exact hY_j2 h2
              · have hj1_0 : j + 1 ≠ 0 := by omega
                have hj1_1 : j + 1 ≠ 1 := by omega
                have hj1_2 : j + 1 ≠ 2 := by omega
                have hY_eq : Y0 L U (j + 1) - Y0 L U j =
                    (polaronR d U) ^ (-(2 : ℝ)) +
                    (((j + 1 : ℕ) : ℝ) * (holeDensity d L (j + 1)) ^ ((2 : ℝ) / d.toReal) -
                      (j : ℝ) * (holeDensity d L j) ^ ((2 : ℝ) / d.toReal)) := by
                  dsimp only [Y0]
                  simp only [h0, h1, h2, hj1_0, hj1_1, hj1_2, ↓reduceIte]
                  push_cast; ring
                rw [hY_eq, abs_le]
                have hst1 : 0 ≤ ((j + 1 : ℕ) : ℝ) * (holeDensity d L (j + 1)) ^ ((2 : ℝ) / d.toReal) -
                    (j : ℝ) * (holeDensity d L j) ^ ((2 : ℝ) / d.toReal) := hstep.1
                have hst2 : ((j + 1 : ℕ) : ℝ) * (holeDensity d L (j + 1)) ^ ((2 : ℝ) / d.toReal) -
                    (j : ℝ) * (holeDensity d L j) ^ ((2 : ℝ) / d.toReal) ≤ 3 := hstep.2
                constructor <;> linarith
        have hYb := abs_le.mp hY_diff
        have hd_pos : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
        constructor <;> linarith
      localized_lower_T := fun L U h ell _ hU _ _ hell => by
        have hU_pos : 0 < U := by linarith
        have hell_pos : 0 < ell := by linarith
        have hEq : M.T L U h - M.G L U = shiftB (M.F L U h) (M.F L U 0) U h := by
          change ((h : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U h) - 0 =
            U * (h : ℝ) / 2 + (-2 * d.toReal * (h : ℝ) + Y0 L U h) -
              (-2 * d.toReal * ((0 : ℕ) : ℝ) + Y0 L U 0)
          simp only [Y0, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
          ring
        rw [hEq]
        have herr : 0 ≤ 1 * (h : ℝ) *
            (ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2) := by
          positivity
        linarith
      localized_upper_E := fun L U h ell _ hU _ _ hell => by
        have hU_pos : 0 < U := by linarith
        have hell_pos : 0 < ell := by linarith
        have hEq : M.E L U h - M.E L U 0 = shiftB (M.F L U h) (M.F L U 0) U h := by
          change ((h : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U h) -
            (((0 : ℕ) : ℝ) * (U / 2 - 2 * d.toReal) + Y0 L U 0) =
            U * (h : ℝ) / 2 + (-2 * d.toReal * (h : ℝ) + Y0 L U h) -
              (-2 * d.toReal * ((0 : ℕ) : ℝ) + Y0 L U 0)
          simp only [Y0, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
          ring
        rw [hEq]
        have herr : 0 ≤ 1 * (h : ℝ) *
            (ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U) := by
          positivity
        linarith
    }
    winding := {
      U_wind := 4
      C_wind := 1
      hU_wind_pos := by norm_num
      hC_wind_pos := zero_lt_one
      partition_beta_limit := fun L U h B _ hU _ hhN hB => by
        have h1 := hB h 0 hhN (Nat.zero_le _) (by omega)
        have hC : 0 ≤ 1 * (h : ℝ) / U := by positivity
        simp only [Nat.cast_zero, mul_zero, add_zero] at h1
        change B ≤ M.T L U h
        linarith
    }
    ball := {
      bessel_2d_eigenvalues := fun hd => by
        subst hd
        exact ⟨j01, j11, hj01_pos, hj11_pos, hj01_lt_pos, hj01_zero, hj11_zero, hj11_min, rfl, le_refl _⟩
      bessel_3d_eigenvalues := fun hd => by
        subst hd
        refine ⟨rfl, ?_⟩
        intro k11 hk _ _
        have h1 : (1 : ℝ) < k11 := lt_trans (by linarith [Real.pi_gt_three]) hk
        change (1 : ℝ) ≤ k11 ^ 2
        nlinarith
      one_hole_lower_tJ := fun ε hε => ⟨1, zero_lt_one, 1, zero_lt_one, fun L U _ hU _ _ => by
        rw [hMY]; simp only [Y0, one_ne_zero, ↓reduceIte]
        have h1 : (polaronR d U) ^ 2 * (C1 * (polaronR d U) ^ (-(2 : ℝ))) = C1 := by
          calc (polaronR d U) ^ 2 * (C1 * (polaronR d U) ^ (-(2 : ℝ)))
              = C1 * ((polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ))) := by ring
            _ = C1 := by rw [polaronR_sq_mul_neg_two d hU, mul_one]
        change M.C1 - ε ≤ _
        have hMC1 : M.C1 = C1 := rfl
        linarith⟩
      one_hole_upper_tJ := fun r ε hr hε => ⟨1, zero_lt_one, 1, zero_lt_one, fun L U _ hU _ _ => by
        rw [hMY]; simp only [Y0, one_ne_zero, ↓reduceIte]
        have h1 : (polaronR d U) ^ 2 * (C1 * (polaronR d U) ^ (-(2 : ℝ))) = C1 := by
          calc (polaronR d U) ^ 2 * (C1 * (polaronR d U) ^ (-(2 : ℝ)))
              = C1 * ((polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ))) := by ring
            _ = C1 := by rw [polaronR_sq_mul_neg_two d hU, mul_one]
        have hle := hC1_opt.2 r hr
        linarith⟩
      two_hole_upper := fun m r ε hr hε => by
        let M₀ : ℝ := max 1 (Real.sqrt (2 / ε) + 1)
        refine ⟨1, zero_lt_one, M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
        intro L U hL hU _ hLR
        have hZ : M.Z m L U 2 = Y0 L U 2 := by cases m <;> simp [HubbardTheory.Z, hMX, hMY]
        rw [hZ]
        simp only [Y0, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
        have hR := polaronR_pos d hU
        have hL_pos : (0 : ℝ) < (L : ℝ) := by
          have : 4 ≤ L := hL.1; exact_mod_cast (by omega : 0 < L)
        have h1 : (polaronR d U) ^ 2 * (C2 * (polaronR d U) ^ (-(2 : ℝ))) = C2 := by
          calc (polaronR d U) ^ 2 * (C2 * (polaronR d U) ^ (-(2 : ℝ)))
              = C2 * ((polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ))) := by ring
            _ = C2 := by rw [polaronR_sq_mul_neg_two d hU, mul_one]
        have hδ2_eq : (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal) =
            (2 : ℝ) ^ ((2 : ℝ) / d.toReal) * (L : ℝ) ^ (-(2 : ℝ)) := by
          unfold holeDensity torusSites
          rw [Nat.cast_pow, Nat.cast_ofNat]
          have hLp : (L : ℝ) ^ d.toNat = (L : ℝ) ^ d.toReal := by
            cases d <;> norm_num [Dim.toNat, Dim.toReal]
          rw [hLp, Real.div_rpow (by norm_num) (by positivity),
              ← Real.rpow_mul (le_of_lt hL_pos)]
          have hexp : d.toReal * ((2 : ℝ) / d.toReal) = 2 := by
            cases d <;> norm_num [Dim.toReal]
          rw [hexp, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hL_pos)]
        have h2pow_le2 : (2 : ℝ) ^ ((2 : ℝ) / d.toReal) ≤ 2 := by
          calc (2 : ℝ) ^ ((2 : ℝ) / d.toReal) ≤ (2 : ℝ) ^ (1 : ℝ) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                cases d <;> norm_num [Dim.toReal]
            _ = 2 := Real.rpow_one 2
        have hM₀_gt : Real.sqrt (2 / ε) < M₀ := by
          have : Real.sqrt (2 / ε) + 1 ≤ M₀ := le_max_right _ _
          linarith
        have hM₀_sq : 2 / ε < M₀ ^ 2 := by
          have h0 : 0 ≤ Real.sqrt (2 / ε) := Real.sqrt_nonneg _
          have hsq : Real.sqrt (2 / ε) ^ 2 = 2 / ε := Real.sq_sqrt (by positivity)
          nlinarith
        have hRL_sq : (polaronR d U) ^ 2 * (L : ℝ) ^ (-(2 : ℝ)) ≤ 1 / M₀ ^ 2 := by
          rw [Real.rpow_neg (le_of_lt hL_pos), Real.rpow_two, one_div]
          have hsq : M₀ ^ 2 * (polaronR d U) ^ 2 ≤ (L : ℝ) ^ 2 := by
            have hM₀_nonneg : 0 ≤ M₀ := le_trans zero_le_one (le_max_left _ _)
            have h1 : (M₀ * polaronR d U) ^ 2 ≤ (L : ℝ) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hM₀_nonneg (le_of_lt hR)) hLR 2
            linarith [show (M₀ * polaronR d U) ^ 2 = M₀ ^ 2 * (polaronR d U) ^ 2 by ring]
          have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hL_pos)]
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (M₀ ^ 2)⁻¹)
          have hsimp : (M₀ ^ 2)⁻¹ * (M₀ ^ 2 * (polaronR d U) ^ 2) = (polaronR d U) ^ 2 := by
            field_simp
          linarith
        have hterm2 : (polaronR d U) ^ 2 * (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal) ≤ ε := by
          rw [hδ2_eq]
          have hrew : (polaronR d U) ^ 2 * ((2 : ℝ) ^ ((2 : ℝ) / d.toReal) * (L : ℝ) ^ (-(2 : ℝ))) =
              (2 : ℝ) ^ ((2 : ℝ) / d.toReal) * ((polaronR d U) ^ 2 * (L : ℝ) ^ (-(2 : ℝ))) := by ring
          rw [hrew]
          have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have h2_div : 2 * (1 / M₀ ^ 2) ≤ ε := by
            have h1 : 2 / M₀ ^ 2 < ε := by
              rw [div_lt_iff₀ (sq_pos_of_pos hM₀_pos)]
              have := mul_lt_mul_of_pos_left hM₀_sq hε
              have hsimp : ε * (2 / ε) = 2 := by field_simp
              linarith
            have h2 : 2 * (1 / M₀ ^ 2) = 2 / M₀ ^ 2 := by ring
            linarith
          calc (2 : ℝ) ^ ((2 : ℝ) / d.toReal) * ((polaronR d U) ^ 2 * (L : ℝ) ^ (-(2 : ℝ)))
              ≤ 2 * (1 / M₀ ^ 2) := mul_le_mul h2pow_le2 hRL_sq (by positivity) (by norm_num)
            _ ≤ ε := h2_div
        have hle := hC2_opt.2 r hr
        have hdist : (polaronR d U) ^ 2 *
            (C2 * (polaronR d U) ^ (-(2 : ℝ)) + (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) =
            C2 + (polaronR d U) ^ 2 * (holeDensity d L 2) ^ ((2 : ℝ) / d.toReal) := by
          rw [mul_add, h1]
        have hMC2 : M.lam1 + M.lam2 = lam1 + lam2 := rfl
        have hMa : M.a = 1 := rfl
        have hMo : M.omega_d = 1 := rfl
        rw [hMC2, hMa, hMo]
        linarith
      particle_hole_sym := fun L U _ _ => by simp [M]
    }
    pin := {
      projVacancyL1Err := fun _ _ _ _ _ _ => 0
      defectTransferErr := fun _ _ _ _ _ _ => 0
      proj_box_stability := fun _ _ _ ε _ _ hε => ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ => by simpa using hε⟩
      defect_transfer_vanishes := fun _ _ _ ε _ _ hε => ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ => by simpa using hε⟩
      vacancy_transfer_bound := fun _ _ _ _ _ _ => by simp [M]
      deficit_transfer_bound := fun _ _ _ _ _ _ => by simp [M]
      projTotalSpinSq := fun _ _ _ _ _ => 1 / 4
      avgPairSinglet := fun _ _ _ _ _ => 0
      pinned_singlet_vanishes := fun _ _ ε _ hε => ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ => by simpa using hε⟩
      R_spin := 1
      M_spin := 1
      C_diag := 1
      hR_spin_pos := zero_lt_one
      hM_spin_pos := zero_lt_one
      hC_diag_pos := zero_lt_one
      proj_total_spin_decomp := fun _ _ U _ _ _ hU _ _ _ => by
        have hR := polaronR_pos d hU
        simp only [sub_zero, sub_self, abs_zero]
        positivity
      spin_physical_transfer := fun _ _ ε _ hε => ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ => by simpa [M] using hε⟩
    }
    phase := {
      C_seg := 1
      C_poinc := 1
      hC_seg_pos := zero_lt_one
      hC_poinc_pos := zero_lt_one
      joint_field_extraction := fun m c Lseq Useq hseq ψseq ω hc0 hc1 hjoint hlim => by
        let ωr : ℝ := ω
        have hω_eq : ωr = 1 - c / 2 := by
          by_contra hne
          have hε : 0 < |ωr - (1 - c / 2)| := abs_pos.mpr (sub_ne_zero.mpr hne)
          obtain ⟨N₁, hN₁⟩ := hlim 0 (|ωr - (1 - c / 2)| / 2) (by linarith)
          obtain ⟨N₂, hN₂⟩ := hjoint.2.2.2 (|ωr - (1 - c / 2)|) hε
          let n := max N₁ N₂
          have h1 : |(1 - holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal / 2) - ωr| <
              |ωr - (1 - c / 2)| / 2 := hN₁ n (le_max_left _ _)
          have h2 := hN₂ n (le_max_right _ _)
          have hdiff : |(1 - holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal / 2) - (1 - c / 2)| <
              |ωr - (1 - c / 2)| / 2 := by
            have hrew : (1 - holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal / 2) - (1 - c / 2) =
                -(holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal - c) / 2 := by ring
            rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have htri := abs_sub_le ωr
            (1 - holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal / 2) (1 - c / 2)
          rw [abs_sub_comm ωr (1 - holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal / 2)] at htri
          linarith
        refine ⟨c / 2, (0 : ℝ), (1 : ℝ), by linarith, by linarith, trivial, trivial, rfl, rfl,
          ?_, by change (1 : ℝ) * (c / 2) ≤ 1 * c; linarith, ?_⟩
        · intro w
          change ωr = (c / 2) * 0 + (1 - c / 2) * 1
          linarith
        · intro b hb
          rcases le_total b 1 with hb1 | hb1
          · have hbd : b ^ d.toReal ≤ 1 := Real.rpow_le_one (le_of_lt hb) hb1 (by cases d <;> norm_num [Dim.toReal])
            have h1 : c * b ^ d.toReal ≤ c := by nlinarith
            have h2 : 0 ≤ 1 * c * b ^ (d.toReal + 2) := by positivity
            linarith
          · have hbd : b ^ d.toReal ≤ b ^ (d.toReal + 2) :=
              Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
            have h1 : c * b ^ d.toReal ≤ 1 * c * b ^ (d.toReal + 2) := by nlinarith
            linarith
    }
  }

end HubbardCoexistence.Proofs
