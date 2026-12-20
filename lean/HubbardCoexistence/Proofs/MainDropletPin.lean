-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.SpinCore
public import HubbardCoexistence.Defs.Inputs
import HubbardCoexistence.Proofs.AnalyticCores
import HubbardCoexistence.Proofs.MainTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HubbardCoexistence.Proofs

/-- Helper: if `U > 0` and `R₀ ≤ polaronR d U` with `R₀ > 0`, then `4 * R₀^(d+2) ≤ U`
(inverse direction of `polaronR_ge_of_U_ge`). -/
lemma U_ge_of_polaronR_ge (d : Dim) {R₀ U : ℝ} (hR₀ : 0 < R₀) (hU : 0 < U)
    (hR : R₀ ≤ polaronR d U) :
    4 * R₀ ^ (d.toReal + 2) ≤ U := by
  have hd2 : 0 < d.toReal + 2 := by cases d <;> norm_num [Dim.toReal]
  have hpow : R₀ ^ (d.toReal + 2) ≤ (polaronR d U) ^ (d.toReal + 2) :=
    Real.rpow_le_rpow (le_of_lt hR₀) hR (le_of_lt hd2)
  have hRp : (polaronR d U) ^ (d.toReal + 2) = U / 4 := by
    unfold polaronR exchangeJ
    rw [← Real.rpow_mul (by positivity)]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -(1 : ℝ) := by
      field_simp
    rw [hexp, Real.rpow_neg_one, inv_div]
  rw [hRp] at hpow
  linarith

/-- Helper: exact algebraic identity `2 E_1 - E_2 - E_0 = 2 X_1 - X_2`. -/
lemma binding_diff_hubbard (d : Dim) (E_0 E_1 E_2 U : ℝ) :
    2 * E_1 - E_2 - E_0 = 2 * excessX d E_1 E_0 U 1 - excessX d E_2 E_0 U 2 := by
  unfold excessX
  push_cast
  ring

/-- Helper: exact algebraic identity `2 F_1 - F_2 - F_0 = 2 Y_1 - Y_2`. -/
lemma binding_diff_tJ (d : Dim) (F_0 F_1 F_2 : ℝ) :
    2 * F_1 - F_2 - F_0 = 2 * excessY d F_1 F_0 1 - excessY d F_2 F_0 2 := by
  unfold excessY
  push_cast
  ring

/-- Section 6.3: Strict continuum two-hole binding gap `C_2 < 2 C_1`, deduced from
separation of variables on `B_1` together with the unconditional Bessel (`d = 2`) and
spherical Bessel (`d = 3`) eigenvalue inequalities and continuum scaling equivalence. -/
theorem sec_6_3_binding_gap_from_bessel_of
    {d : Dim} (M : HubbardTheory d) (B : ContinuumBallInputs M)
    (hcrit : optimalEnergy d (M.lam1 + M.lam2) M.a M.omega_d <
        2 * optimalEnergy d M.lam1 M.a M.omega_d ↔
        1 + M.lam2 / M.lam1 < (2 : ℝ) ^ (1 + 2 / d.toReal))
    (hbessel2 :
      (∀ x : ℝ, 0 ≤ x → x ≤ (240 : ℝ) / 100 → 0 < besselJ 0 x) ∧
      (∀ x : ℝ, 0 < x → x ≤ (240 : ℝ) / 100 → 0 < besselJ 1 x) ∧
      besselJ 1 ((384 : ℝ) / 100) < 0 ∧
      (∃ y : ℝ, (240 : ℝ) / 100 < y ∧ y < (384 : ℝ) / 100 ∧ besselJ 1 y = 0) ∧
      (∀ j01 j11 : ℝ, (240 : ℝ) / 100 < j01 → 0 < j11 → j11 < (384 : ℝ) / 100 →
        1 + j11 ^ 2 / j01 ^ 2 < (2 : ℝ) ^ (1 + 2 / Dim.d2.toReal)))
    (hbessel3 :
      0 < sphericalBesselFn Real.pi ∧
      sphericalBesselFn ((450 : ℝ) / 100) < 0 ∧
      (∃ k11 : ℝ, Real.pi < k11 ∧ k11 < (450 : ℝ) / 100 ∧ sphericalBesselFn k11 = 0) ∧
      (∀ k11 : ℝ, 0 < k11 → k11 < (450 : ℝ) / 100 →
        1 + k11 ^ 2 / Real.pi ^ 2 < (2 : ℝ) ^ (1 + 2 / Dim.d3.toReal))) :
    M.C2 < 2 * M.C1 := by
  unfold HubbardTheory.C2 HubbardTheory.C1
  rw [hcrit]
  cases d with
  | d2 =>
    obtain ⟨j01, j11, hj01_pos, hj11_pos, _, hj01_zero, _, hj11_min, hlam1, hlam2⟩ :=
      B.bessel_2d_eigenvalues rfl
    have hj01_gt : (240 : ℝ) / 100 < j01 := by
      by_contra hle
      push Not at hle
      have hpos := hbessel2.1 j01 (le_of_lt hj01_pos) hle
      linarith
    obtain ⟨y, hy_gt, hy_lt, hy_zero⟩ := hbessel2.2.2.2.1
    have hj11_lt : j11 < (384 : ℝ) / 100 :=
      lt_of_le_of_lt (hj11_min y (by linarith) hy_zero) hy_lt
    have hstrict := hbessel2.2.2.2.2 j01 j11 hj01_gt hj11_pos hj11_lt
    have hdiv_le : M.lam2 / M.lam1 ≤ j11 ^ 2 / j01 ^ 2 := by
      rw [hlam1]
      exact div_le_div_of_nonneg_right hlam2 (by positivity)
    linarith
  | d3 =>
    obtain ⟨hlam1, hlam2_of⟩ := B.bessel_3d_eigenvalues rfl
    obtain ⟨k11, hk_gt, hk_lt, hk_zero⟩ := hbessel3.2.2.1
    have hlam2 : M.lam2 ≤ k11 ^ 2 := hlam2_of k11 hk_gt (by linarith) hk_zero
    have hk_pos : 0 < k11 := lt_trans Real.pi_pos hk_gt
    have hstrict := hbessel3.2.2.2 k11 hk_pos hk_lt
    have hdiv_le : M.lam2 / M.lam1 ≤ k11 ^ 2 / Real.pi ^ 2 := by
      rw [hlam1]
      exact div_le_div_of_nonneg_right hlam2 (by positivity)
    linarith

/-- Section 6.3: Projected `t-J` one-hole energy asymptotic `R^2 Y_1 → C_1`. -/
theorem sec_6_3_one_hole_tJ_asymptotic_of
    {d : Dim} (M : HubbardTheory d) (B : ContinuumBallInputs M)
    (hr_pos : 0 < optimalRadius d M.lam1 M.a M.omega_d) :
    JointLimitTo d (fun L U => (polaronR d U) ^ 2 * M.Y L U 1) M.C1 := by
  intro ε hε
  obtain ⟨R₁, hR₁, M₁, hM₁, hlo⟩ := B.one_hole_lower_tJ (ε / 2) (by linarith)
  obtain ⟨R₂, hR₂, M₂, hM₂, hhi⟩ :=
    B.one_hole_upper_tJ (optimalRadius d M.lam1 M.a M.omega_d) (ε / 2) hr_pos (by linarith)
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _),
          max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
  intro L U hL hU hR hLR
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hloU := hlo L U hL hU (le_trans (le_max_left _ _) hR)
    (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hR_pos)) hLR)
  have hhiU := hhi L U hL hU (le_trans (le_max_right _ _) hR)
    (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR_pos)) hLR)
  have hC1_eq : ballEnergy d M.lam1 M.a M.omega_d (optimalRadius d M.lam1 M.a M.omega_d) = M.C1 := rfl
  rw [hC1_eq] at hhiU
  rw [abs_lt]
  constructor <;> linarith

/-- Theorem 1.3 (one-hole asymptotic): As `R → ∞` with `L / R → ∞`,
both `R^2 X_1 → C_1` and `R^2 Y_1 → C_1`. -/
theorem theorem_1_3_one_hole_asymptotic_of
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (hr_pos : 0 < optimalRadius d M.lam1 M.a M.omega_d) :
    JointLimitTo d (fun L U => (polaronR d U) ^ 2 * M.X L U 1) M.C1 ∧
    JointLimitTo d (fun L U => (polaronR d U) ^ 2 * M.Y L U 1) M.C1 := by
  have hY := sec_6_3_one_hole_tJ_asymptotic_of M I.ball hr_pos
  refine ⟨?_, hY⟩
  obtain ⟨U_cmp, C_cmp, hU_cmp, hC_cmp, hcmp⟩ := theorem_1_2_uniform_comparison M I
  intro ε hε
  obtain ⟨R_y, hR_y, M_y, hM_y, hY_lim⟩ := hY (ε / 2) (by linarith)
  obtain ⟨U_dom, hU_dom1, hdom⟩ :=
    sec_5_error_dominance_over_R d (ε / (4 * C_cmp)) (by positivity)
  let U_req : ℝ := max U_cmp U_dom
  have hU_req_pos : 0 < U_req := lt_of_lt_of_le hU_cmp (le_max_left _ _)
  let R_req : ℝ := max R_y (polaronR d U_req + 1)
  have hR_req_pos : 0 < R_req := lt_of_lt_of_le hR_y (le_max_left _ _)
  refine ⟨R_req, hR_req_pos, M_y, hM_y, ?_⟩
  intro L U hL hU hR hLR
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hR_y_le : R_y ≤ polaronR d U := le_trans (le_max_left _ _) hR
  have hY_eps := hY_lim L U hL hU hR_y_le hLR
  have hR_u_le : polaronR d U_req ≤ polaronR d U := by
    have : polaronR d U_req + 1 ≤ polaronR d U := le_trans (le_max_right _ _) hR
    linarith
  have hU_ge_req : U_req ≤ U := by
    have hRp := U_ge_of_polaronR_ge d (polaronR_pos d hU_req_pos) hU hR_u_le
    have h4R : 4 * (polaronR d U_req) ^ (d.toReal + 2) = U_req := by
      unfold polaronR exchangeJ
      rw [← Real.rpow_mul (by positivity)]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -(1 : ℝ) := by
        cases d <;> norm_num [Dim.toReal]
      rw [hexp, Real.rpow_neg_one, inv_div]
      ring
    linarith
  have h1_le_N : 1 ≤ torusSites d L := by
    unfold torusSites
    have h4 : 4 ≤ L := hL.1
    have hpow : 4 ^ d.toNat ≤ L ^ d.toNat := Nat.pow_le_pow_left h4 _
    cases d <;> simp only [Dim.toNat] at hpow ⊢ <;> omega
  have hdiff := hcmp L U 1 hL (le_trans (le_max_left _ _) hU_ge_req) (le_refl 1) h1_le_N
  have hdomU := hdom U (le_trans (le_max_right _ _) hU_ge_req)
  have hR2_diff : |(polaronR d U) ^ 2 * M.X L U 1 - (polaronR d U) ^ 2 * M.Y L U 1| ≤ ε / 4 := by
    have hfac : (polaronR d U) ^ 2 * M.X L U 1 - (polaronR d U) ^ 2 * M.Y L U 1 =
        (polaronR d U) ^ 2 * (M.X L U 1 - M.Y L U 1) := by ring
    rw [hfac, abs_mul, abs_of_pos (sq_pos_of_pos hR_pos)]
    have hstep1 : C_cmp * ((1 : ℕ) : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤
        (ε / 4) * (polaronR d U) ^ (-(2 : ℝ)) := by
      simp only [Nat.cast_one, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hdomU (le_of_lt hC_cmp)
      have hsimp : C_cmp * (ε / (4 * C_cmp) * (polaronR d U) ^ (-(2 : ℝ))) =
          (ε / 4) * (polaronR d U) ^ (-(2 : ℝ)) := by
        have hne : C_cmp ≠ 0 := ne_of_gt hC_cmp
        field_simp
      linarith
    calc (polaronR d U) ^ 2 * |M.X L U 1 - M.Y L U 1|
        ≤ (polaronR d U) ^ 2 * ((ε / 4) * (polaronR d U) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_trans hdiff hstep1) (by positivity)
      _ = (ε / 4) * ((polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ))) := by ring
      _ = ε / 4 := by rw [polaronR_sq_mul_neg_two d hU, mul_one]
  have h1 := abs_lt.mp hY_eps
  have h2 := abs_le.mp hR2_diff
  rw [abs_lt]
  constructor <;> linarith

/-- Theorem 1.3 (two-hole binding, unpinned): Eventually as `R → ∞` with `L / R → ∞`,
`c_d R^{-2} ≤ 2 E_1 - E_2 - E_0 ≤ C_d R^{-2}` and
`c_d R^{-2} ≤ 2 F_1 - F_2 - F_0 ≤ C_d R^{-2}` without any pinning potential. -/
theorem theorem_1_3_two_hole_binding_of
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (hr1_pos : 0 < optimalRadius d M.lam1 M.a M.omega_d)
    (hr2_pos : 0 < optimalRadius d (M.lam1 + M.lam2) M.a M.omega_d)
    (hC1_pos : 0 < M.C1)
    (hgap : M.C2 < 2 * M.C1) :
    ∃ (c_d C_d R₀ M₀ : ℝ), 0 < c_d ∧ 0 < C_d ∧ 0 < R₀ ∧ 0 < M₀ ∧
      ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U →
        R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
        c_d * (polaronR d U) ^ (-(2 : ℝ)) ≤ 2 * M.E L U 1 - M.E L U 2 - M.E L U 0 ∧
        2 * M.E L U 1 - M.E L U 2 - M.E L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ)) ∧
        c_d * (polaronR d U) ^ (-(2 : ℝ)) ≤ 2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ∧
        2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ)) := by
  let Δ : ℝ := 2 * M.C1 - M.C2
  have hΔ_pos : 0 < Δ := by linarith
  have ⟨hX1, hY1⟩ := theorem_1_3_one_hole_asymptotic_of M I hr1_pos
  obtain ⟨Rx1, hRx1, Mx1, hMx1, hX1_lim⟩ := hX1 (Δ / 6) (by linarith)
  obtain ⟨Ry1, hRy1, My1, hMy1, hY1_lim⟩ := hY1 (Δ / 6) (by linarith)
  let r2 := optimalRadius d (M.lam1 + M.lam2) M.a M.omega_d
  obtain ⟨Rx2, hRx2, Mx2, hMx2, hX2_hi⟩ :=
    I.ball.two_hole_upper .hubbard r2 (Δ / 6) hr2_pos (by linarith)
  obtain ⟨Ry2, hRy2, My2, hMy2, hY2_hi⟩ :=
    I.ball.two_hole_upper .tJ r2 (Δ / 6) hr2_pos (by linarith)
  obtain ⟨U_cr, C'_cr, c_cr, C_cr, hU_cr, hC'_cr, hc_cr, _, hcross⟩ :=
    theorem_1_2_crossover_bounds M I
  let R_cr : ℝ := polaronR d U_cr + 1
  let R₀ : ℝ := max (max (max Rx1 Ry1) (max Rx2 Ry2)) R_cr
  let M₀ : ℝ := max (max (max Mx1 My1) (max Mx2 My2)) C'_cr
  have hR₀_pos : 0 < R₀ :=
    lt_of_lt_of_le hRx1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le hMx1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨Δ / 2, 2 * M.C1 + Δ, R₀, M₀, by linarith, by linarith, hR₀_pos, hM₀_pos, ?_⟩
  intro L U hL hU hR hLR
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hR2_pos : 0 < (polaronR d U) ^ 2 := sq_pos_of_pos hR_pos
  have hRneg2_pos : 0 < (polaronR d U) ^ (-(2 : ℝ)) := by positivity
  -- Helper to extract each sub-threshold cleanly
  have hR_x1 : Rx1 ≤ polaronR d U :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hR
  have hR_y1 : Ry1 ≤ polaronR d U :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hR
  have hR_x2 : Rx2 ≤ polaronR d U :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR
  have hR_y2 : Ry2 ≤ polaronR d U :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR
  have hR_cr : R_cr ≤ polaronR d U := le_trans (le_max_right _ _) hR
  have hM_x1 : Mx1 * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (le_of_lt hR_pos)) hLR
  have hM_y1 : My1 * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (le_of_lt hR_pos)) hLR
  have hM_x2 : Mx2 * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (le_of_lt hR_pos)) hLR
  have hM_y2 : My2 * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (le_of_lt hR_pos)) hLR
  have hM_cr : C'_cr * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR_pos)) hLR
  have hU_ge_cr : U_cr ≤ U := by
    have hR_le : polaronR d U_cr ≤ polaronR d U := by linarith
    have hRp := U_ge_of_polaronR_ge d (polaronR_pos d hU_cr) hU hR_le
    have h4R : 4 * (polaronR d U_cr) ^ (d.toReal + 2) = U_cr := by
      unfold polaronR exchangeJ
      rw [← Real.rpow_mul (by positivity)]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -(1 : ℝ) := by
        cases d <;> norm_num [Dim.toReal]
      rw [hexp, Real.rpow_neg_one, inv_div]
      ring
    linarith
  have h2_le_N : 2 ≤ torusSites d L := by
    unfold torusSites
    have h4 : 4 ≤ L := hL.1
    have hpow : 4 ^ d.toNat ≤ L ^ d.toNat := Nat.pow_le_pow_left h4 _
    cases d <;> simp only [Dim.toNat] at hpow ⊢ <;> omega
  have hX1_b := abs_lt.mp (hX1_lim L U hL hU hR_x1 hM_x1)
  have hY1_b := abs_lt.mp (hY1_lim L U hL hU hR_y1 hM_y1)
  have hX2_u : (polaronR d U) ^ 2 * M.X L U 2 ≤ M.C2 + Δ / 6 :=
    hX2_hi L U hL hU hR_x2 hM_x2
  have hY2_u : (polaronR d U) ^ 2 * M.Y L U 2 ≤ M.C2 + Δ / 6 :=
    hY2_hi L U hL hU hR_y2 hM_y2
  have hX2_nonneg : 0 ≤ M.X L U 2 := by
    have hlo := (hcross .hubbard L U 2 hL hU_ge_cr hM_cr (by omega) h2_le_N).1
    change c_cr * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) ≤
      M.X L U 2 / ((2 : ℕ) : ℝ) at hlo
    have hmx_nonneg : 0 ≤ max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) :=
      le_trans (le_of_lt hRneg2_pos) (le_max_left _ _)
    have hpos_lo : 0 ≤ c_cr * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) :=
      mul_nonneg (le_of_lt hc_cr) hmx_nonneg
    have hdiv_nonneg : 0 ≤ M.X L U 2 / (2 : ℝ) := by
      simp only [Nat.cast_ofNat] at hlo
      linarith
    linarith
  have hY2_nonneg : 0 ≤ M.Y L U 2 := by
    have hlo := (hcross .tJ L U 2 hL hU_ge_cr hM_cr (by omega) h2_le_N).1
    change c_cr * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) ≤
      M.Y L U 2 / ((2 : ℕ) : ℝ) at hlo
    have hmx_nonneg : 0 ≤ max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) :=
      le_trans (le_of_lt hRneg2_pos) (le_max_left _ _)
    have hpos_lo : 0 ≤ c_cr * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L 2) ^ ((2 : ℝ) / d.toReal)) :=
      mul_nonneg (le_of_lt hc_cr) hmx_nonneg
    have hdiv_nonneg : 0 ≤ M.Y L U 2 / (2 : ℝ) := by
      simp only [Nat.cast_ofNat] at hlo
      linarith
    linarith
  -- Convert R^2-scaled inequalities to R^{-2} inequalities
  have hE_eq : 2 * M.E L U 1 - M.E L U 2 - M.E L U 0 = 2 * M.X L U 1 - M.X L U 2 :=
    binding_diff_hubbard d (M.E L U 0) (M.E L U 1) (M.E L U 2) U
  have hF_eq : 2 * M.F L U 1 - M.F L U 2 - M.F L U 0 = 2 * M.Y L U 1 - M.Y L U 2 :=
    binding_diff_tJ d (M.F L U 0) (M.F L U 1) (M.F L U 2)
  have hscale_lo : ∀ a b : ℝ, a ≤ (polaronR d U) ^ 2 * b → a * (polaronR d U) ^ (-(2 : ℝ)) ≤ b := by
    intro a b hab
    have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hRneg2_pos)
    have hsimp : (polaronR d U) ^ 2 * b * (polaronR d U) ^ (-(2 : ℝ)) = b := by
      calc (polaronR d U) ^ 2 * b * (polaronR d U) ^ (-(2 : ℝ))
          = b * ((polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ))) := by ring
        _ = b := by rw [polaronR_sq_mul_neg_two d hU, mul_one]
    linarith
  have hscale_hi : ∀ a b : ℝ, (polaronR d U) ^ 2 * b ≤ a → b ≤ a * (polaronR d U) ^ (-(2 : ℝ)) := by
    intro a b hab
    have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hRneg2_pos)
    have hsimp : (polaronR d U) ^ 2 * b * (polaronR d U) ^ (-(2 : ℝ)) = b := by
      calc (polaronR d U) ^ 2 * b * (polaronR d U) ^ (-(2 : ℝ))
          = b * ((polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ))) := by ring
        _ = b := by rw [polaronR_sq_mul_neg_two d hU, mul_one]
    linarith
  rw [hE_eq, hF_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hscale_lo (Δ / 2) (2 * M.X L U 1 - M.X L U 2) (by linarith)
  · apply hscale_hi (2 * M.C1 + Δ) (2 * M.X L U 1 - M.X L U 2)
    have hX2_r2 : 0 ≤ (polaronR d U) ^ 2 * M.X L U 2 := mul_nonneg (le_of_lt hR2_pos) hX2_nonneg
    linarith
  · exact hscale_lo (Δ / 2) (2 * M.Y L U 1 - M.Y L U 2) (by linarith)
  · apply hscale_hi (2 * M.C1 + Δ) (2 * M.Y L U 1 - M.Y L U 2)
    have hY2_r2 : 0 ≤ (polaronR d U) ^ 2 * M.Y L U 2 := mul_nonneg (le_of_lt hR2_pos) hY2_nonneg
    linarith

/-- Theorem 1.3 (charge gap corollary): By particle-hole symmetry on even bipartite tori,
the Hubbard charge gap satisfies `E_1 + E_{-1} - 2 E_0 = U - 4 d + 2 C_1 R^{-2} + o(R^{-2})`
as `R → ∞` with `L / R → ∞`. -/
theorem theorem_1_3_charge_gap_corollary_of
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (hr1_pos : 0 < optimalRadius d M.lam1 M.a M.omega_d) :
    JointLimitTo d
      (fun L U =>
        (polaronR d U) ^ 2 * ((M.E L U 1 + M.E_plus1 L U - 2 * M.E L U 0) - (U - 4 * d.toReal)))
      (2 * M.C1) := by
  have hX1 := (theorem_1_3_one_hole_asymptotic_of M I hr1_pos).1
  intro ε hε
  obtain ⟨R₀, hR₀, M₀, hM₀, hlim⟩ := hX1 (ε / 2) (by linarith)
  refine ⟨R₀, hR₀, M₀, hM₀, ?_⟩
  intro L U hL hU hR hLR
  have hsym := I.ball.particle_hole_sym L U hL hU
  have hX1_eps := hlim L U hL hU hR hLR
  have hrew : (polaronR d U) ^ 2 *
      ((M.E L U 1 + M.E_plus1 L U - 2 * M.E L U 0) - (U - 4 * d.toReal)) - 2 * M.C1 =
      2 * ((polaronR d U) ^ 2 * M.X L U 1 - M.C1) := by
    rw [hsym]
    unfold HubbardTheory.X excessX
    push_cast
    ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Theorem 1.3 (thermodynamic-first limits and finite-U binding): Uniformity of the joint limits
implies both thermodynamic-limit-first one-hole asymptotics and two-hole binding for every
sufficiently large finite `U` on all sufficiently large even tori `L ≥ L_0(U)`. -/
theorem theorem_1_3_thermo_first_energy_limits_of
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (hr1_pos : 0 < optimalRadius d M.lam1 M.a M.omega_d)
    (hr2_pos : 0 < optimalRadius d (M.lam1 + M.lam2) M.a M.omega_d)
    (hC1_pos : 0 < M.C1)
    (hgap : M.C2 < 2 * M.C1) :
    (∀ ε : ℝ, 0 < ε → ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∃ L₀ : ℕ,
        ∀ L : ℕ, IsEvenTorusSize L → L₀ ≤ L →
          |(polaronR d U) ^ 2 * M.X L U 1 - M.C1| < ε ∧
          |(polaronR d U) ^ 2 * M.Y L U 1 - M.C1| < ε) ∧
    (∃ (c_d C_d U₀ : ℝ), 0 < c_d ∧ 0 < C_d ∧ 0 < U₀ ∧
      ∀ U : ℝ, U₀ ≤ U → ∃ L₀ : ℕ,
        ∀ L : ℕ, IsEvenTorusSize L → L₀ ≤ L →
          c_d * (polaronR d U) ^ (-(2 : ℝ)) ≤ 2 * M.E L U 1 - M.E L U 2 - M.E L U 0 ∧
          2 * M.E L U 1 - M.E L U 2 - M.E L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ)) ∧
          c_d * (polaronR d U) ^ (-(2 : ℝ)) ≤ 2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ∧
          2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ))) := by
  constructor
  · intro ε hε
    obtain ⟨hX1, hY1⟩ := theorem_1_3_one_hole_asymptotic_of M I hr1_pos
    obtain ⟨Rx, hRx, Mx, hMx, hx⟩ := hX1 ε hε
    obtain ⟨Ry, hRy, My, hMy, hy⟩ := hY1 ε hε
    let R₀ := max Rx Ry
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hRx (le_max_left _ _)
    let U₀ := 4 * R₀ ^ (d.toReal + 2)
    have hU₀_pos : 0 < U₀ := by positivity
    refine ⟨U₀, hU₀_pos, ?_⟩
    intro U hU
    have hU_pos : 0 < U := lt_of_lt_of_le hU₀_pos hU
    have hR_ge : R₀ ≤ polaronR d U := polaronR_ge_of_U_ge d hR₀_pos hU
    let L₀ := Nat.ceil (max Mx My * polaronR d U)
    refine ⟨L₀, ?_⟩
    intro L hL hLge
    have hL_real : max Mx My * polaronR d U ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hLge)
    have hR_pos : 0 < polaronR d U := polaronR_pos d hU_pos
    refine ⟨hx L U hL hU_pos (le_trans (le_max_left _ _) hR_ge)
              (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hR_pos)) hL_real),
            hy L U hL hU_pos (le_trans (le_max_right _ _) hR_ge)
              (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR_pos)) hL_real)⟩
  · obtain ⟨c_d, C_d, R₀, M₀, hc, hC, hR₀, hM₀, hbind⟩ :=
      theorem_1_3_two_hole_binding_of M I hr1_pos hr2_pos hC1_pos hgap
    let U₀ := 4 * R₀ ^ (d.toReal + 2)
    have hU₀_pos : 0 < U₀ := by positivity
    refine ⟨c_d, C_d, U₀, hc, hC, hU₀_pos, ?_⟩
    intro U hU
    have hU_pos : 0 < U := lt_of_lt_of_le hU₀_pos hU
    have hR_ge : R₀ ≤ polaronR d U := polaronR_ge_of_U_ge d hR₀ hU
    let L₀ := Nat.ceil (M₀ * polaronR d U)
    refine ⟨L₀, ?_⟩
    intro L hL hLge
    have hL_real : M₀ * polaronR d U ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hLge)
    exact hbind L U hL hU_pos hR_ge hL_real

/-- Theorem 1.3 (pinned vacancy density): Under weak pin `-λ R^{-2} ∑_{i ∈ D} (1 - n_i)`,
rescaled vacancy probability and net deficit converge in `L^1_loc` to `φ^2` for both models,
deduced from projected box stability and vanishing physical-to-projected transfer error. -/
theorem theorem_1_3_pinned_vacancy_density
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (m : Model) (lam : ℝ) (hlam : 0 < lam) :
    ∀ (M_box ε : ℝ), 0 < M_box → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |M.pinnedVacancyL1Err m L U lam ψ M_box| < ε ∧
          |M.pinnedDeficitL1Err m L U lam ψ M_box| < ε := by
  intro M_box ε hM_box hε
  obtain ⟨R₁, hR₁, M₁, hM₁, hproj⟩ :=
    I.pin.proj_box_stability m lam M_box (ε / 3) hlam hM_box (by linarith)
  obtain ⟨R₂, hR₂, M₂, hM₂, hdef⟩ :=
    I.pin.defect_transfer_vanishes m lam M_box (ε / 3) hlam hM_box (by linarith)
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _),
          max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
  intro L U ψ hL hU hR hLR
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hp := hproj L U ψ hL hU (le_trans (le_max_left _ _) hR)
    (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hR_pos)) hLR)
  have hd := hdef L U ψ hL hU (le_trans (le_max_right _ _) hR)
    (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR_pos)) hLR)
  have hvac := I.pin.vacancy_transfer_bound m L U lam M_box ψ
  have hdfc := I.pin.deficit_transfer_bound m L U lam M_box ψ
  constructor <;> linarith

/-- Theorem 1.3 (pinned total spin): Under the weak pin, `|D|^{-2} ⟨(∑_{i ∈ D} S_i)^2⟩ → 1 / 4`
for both models, deduced from the projected `O(1/|D|)` spin-singlet decomposition, average
pair-singlet vanishing, and vanishing physical-to-projected transfer at fixed `λ > 0`. -/
theorem theorem_1_3_pinned_total_spin
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (m : Model) (lam : ℝ) (hlam : 0 < lam) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |M.pinnedTotalSpinSq m L U lam ψ - (1 / 4 : ℝ)| < ε := by
  intro ε hε
  obtain ⟨R₁, hR₁, M₁, hM₁, hsing⟩ := I.pin.pinned_singlet_vanishes m lam (ε / 3) hlam (by linarith)
  obtain ⟨R₂, hR₂, M₂, hM₂, htr⟩ := I.pin.spin_physical_transfer m lam (ε / 3) hlam (by linarith)
  let R_diag : ℝ := max 1 ((3 * I.pin.C_diag / ε + 1) ^ ((1 : ℝ) / d.toReal))
  let R₀ : ℝ := max (max R₁ R₂) (max I.pin.R_spin R_diag)
  let M₀ : ℝ := max (max M₁ M₂) I.pin.M_spin
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hR₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hM₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨R₀, hR₀_pos, M₀, hM₀_pos, ?_⟩
  intro L U ψ hL hU hR hLR
  have hR_pos : 0 < polaronR d U := polaronR_pos d hU
  have hR1_le : R₁ ≤ polaronR d U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR2_le : R₂ ≤ polaronR d U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRspin_le : I.pin.R_spin ≤ polaronR d U := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hRdiag_le : R_diag ≤ polaronR d U := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hM1_le : M₁ * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt hR_pos)) hLR
  have hM2_le : M₂ * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt hR_pos)) hLR
  have hMspin_le : I.pin.M_spin * polaronR d U ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR_pos)) hLR
  have hsing_eps := hsing L U ψ hL hU hR1_le hM1_le
  have htr_eps := htr L U ψ hL hU hR2_le hM2_le
  have hdecomp := I.pin.proj_total_spin_decomp m L U lam ψ hL hU hlam hRspin_le hMspin_le
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hR_pow_ge : 3 * I.pin.C_diag / ε + 1 ≤ (polaronR d U) ^ d.toReal := by
    have hbase : (3 * I.pin.C_diag / ε + 1) ^ ((1 : ℝ) / d.toReal) ≤ polaronR d U :=
      le_trans (le_max_right _ _) hRdiag_le
    have hnonneg : 0 ≤ 3 * I.pin.C_diag / ε + 1 := by
      have : 0 < 3 * I.pin.C_diag / ε := div_pos (by linarith [I.pin.hC_diag_pos]) hε
      linarith
    calc 3 * I.pin.C_diag / ε + 1
        = ((3 * I.pin.C_diag / ε + 1) ^ ((1 : ℝ) / d.toReal)) ^ d.toReal := by
          rw [← Real.rpow_mul hnonneg]
          have : (1 : ℝ) / d.toReal * d.toReal = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ (polaronR d U) ^ d.toReal :=
          Real.rpow_le_rpow (by positivity) hbase (le_of_lt hd_pos)
  have hdiag_lt : I.pin.C_diag / (polaronR d U) ^ d.toReal < ε / 3 := by
    have hRd_pos : 0 < (polaronR d U) ^ d.toReal := Real.rpow_pos_of_pos hR_pos _
    rw [div_lt_iff₀ hRd_pos]
    have h1 : 3 * I.pin.C_diag / ε < (polaronR d U) ^ d.toReal := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < ε / 3)
    have hsimp : (ε / 3) * (3 * I.pin.C_diag / ε) = I.pin.C_diag := by field_simp
    linarith
  have h1 := abs_le.mp hdecomp
  have h2 := abs_lt.mp hsing_eps
  have h3 := abs_lt.mp htr_eps
  rw [abs_lt]
  constructor <;> linarith

end HubbardCoexistence.Proofs
