-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.SpinCore

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace HubbardCoexistence.Proofs

/-! ### 1. Continuum ball optimization and two-hole binding criterion (§6.2–§6.3) -/

private lemma dim_toReal_pos (d : Dim) : (0 : ℝ) < d.toReal := by
  cases d <;> norm_num [Dim.toReal]

private noncomputable def ballMinClosed (d : Dim) (lam a omega_d : ℝ) : ℝ :=
  ((d.toReal + 2) / d.toReal) ^ (d.toReal / (d.toReal + 2)) *
  ((d.toReal + 2) / 2) ^ ((2 : ℝ) / (d.toReal + 2)) *
  (a * omega_d) ^ ((2 : ℝ) / (d.toReal + 2)) *
  lam ^ (d.toReal / (d.toReal + 2))

private lemma geom_mean_eq_arith_mean2_weighted_iff_pos {p q X Y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hX : 0 < X) (hY : 0 < Y) :
    X ^ p * Y ^ q = p * X + q * Y ↔ X = Y := by
  constructor
  · intro heq
    by_contra hne
    set G : ℝ := X ^ p * Y ^ q
    have hG : 0 < G := mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
    set u : ℝ := X / G
    set v : ℝ := Y / G
    have hu : 0 < u := div_pos hX hG
    have hv : 0 < v := div_pos hY hG
    have hu_ne : u ≠ 1 := by
      intro hu1
      have hXG : X = G := (div_eq_one_iff_eq (ne_of_gt hG)).mp hu1
      have hYG : Y = G := by
        have h1 : p * X + q * Y = G := heq.symm
        nlinarith
      exact hne (hXG.trans hYG.symm)
    have hlu : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu hu_ne
    have hlv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv
    have hlog_sum : p * Real.log u + q * Real.log v = 0 := by
      rw [Real.log_div (ne_of_gt hX) (ne_of_gt hG), Real.log_div (ne_of_gt hY) (ne_of_gt hG)]
      have hlogG : Real.log G = p * Real.log X + q * Real.log Y := by
        dsimp [G]
        rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hX _)) (ne_of_gt (Real.rpow_pos_of_pos hY _)),
            Real.log_rpow hX, Real.log_rpow hY]
      calc p * (Real.log X - Real.log G) + q * (Real.log Y - Real.log G)
          = (p * Real.log X + q * Real.log Y) - (p + q) * Real.log G := by ring
        _ = 0 := by rw [hpq, hlogG]; ring
    have hlin : p * (u - 1) + q * (v - 1) = 0 := by
      dsimp [u, v]
      have hGne : G ≠ 0 := ne_of_gt hG
      have hsum : p * X + q * Y = G := heq.symm
      field_simp
      nlinarith
    nlinarith
  · rintro rfl
    rw [← Real.rpow_add hX, hpq, Real.rpow_one, ← add_mul, hpq, one_mul]

private lemma ballEnergy_ge_closed (d : Dim) {lam a omega_d r : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (homega : 0 < omega_d) (hr : 0 < r) :
    ballMinClosed d lam a omega_d ≤ ballEnergy d lam a omega_d r ∧
    (ballEnergy d lam a omega_d r = ballMinClosed d lam a omega_d ↔
      r = optimalRadius d lam a omega_d) := by
  have hd_pos : (0 : ℝ) < d.toReal := dim_toReal_pos d
  have hd2_pos : (0 : ℝ) < d.toReal + 2 := by linarith
  set p : ℝ := d.toReal / (d.toReal + 2)
  set q : ℝ := 2 / (d.toReal + 2)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp
  set X : ℝ := (lam / p) * r ^ (-(2 : ℝ))
  set Y : ℝ := (a * omega_d / q) * r ^ d.toReal
  have hX : 0 < X := mul_pos (div_pos hlam hp) (Real.rpow_pos_of_pos hr _)
  have hY : 0 < Y := mul_pos (div_pos (mul_pos ha homega) hq) (Real.rpow_pos_of_pos hr _)
  have hrhs : p * X + q * Y = ballEnergy d lam a omega_d r := by
    have hp_ne : p ≠ 0 := ne_of_gt hp
    have hq_ne : q ≠ 0 := ne_of_gt hq
    dsimp [X, Y, ballEnergy]
    field_simp
  have hlhs : X ^ p * Y ^ q = ballMinClosed d lam a omega_d := by
    have hr1 : 0 ≤ r ^ (-(2 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hr _)
    have hr2 : 0 ≤ r ^ d.toReal := le_of_lt (Real.rpow_pos_of_pos hr _)
    dsimp [X, Y, ballMinClosed]
    rw [Real.mul_rpow (by positivity) hr1, Real.mul_rpow (by positivity) hr2,
        ← Real.rpow_mul (le_of_lt hr), ← Real.rpow_mul (le_of_lt hr)]
    have hrcancel : r ^ (-(2 : ℝ) * p) * r ^ (d.toReal * q) = 1 := by
      rw [← Real.rpow_add hr]
      have hexp : -(2 : ℝ) * p + d.toReal * q = 0 := by
        dsimp [p, q]; field_simp; ring
      rw [hexp, Real.rpow_zero]
    calc (lam / p) ^ p * r ^ (-(2 : ℝ) * p) * ((a * omega_d / q) ^ q * r ^ (d.toReal * q))
        = (lam / p) ^ p * (a * omega_d / q) ^ q * (r ^ (-(2 : ℝ) * p) * r ^ (d.toReal * q)) := by ring
      _ = (lam / p) ^ p * (a * omega_d / q) ^ q := by rw [hrcancel, mul_one]
      _ = ((d.toReal + 2) / d.toReal * lam) ^ p * ((d.toReal + 2) / 2 * (a * omega_d)) ^ q := by
            congr 2 <;> [ (dsimp [p]; field_simp); (dsimp [q]; field_simp) ]
      _ = ((d.toReal + 2) / d.toReal) ^ p * lam ^ p *
            (((d.toReal + 2) / 2) ^ q * (a * omega_d) ^ q) := by
            rw [Real.mul_rpow (by positivity) (le_of_lt hlam),
                Real.mul_rpow (by positivity) (by positivity)]
      _ = ((d.toReal + 2) / d.toReal) ^ p * ((d.toReal + 2) / 2) ^ q *
            (a * omega_d) ^ q * lam ^ p := by ring
  constructor
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted (le_of_lt hp) (le_of_lt hq)
      (le_of_lt hX) (le_of_lt hY) hpq
    linarith
  · rw [← hrhs, ← hlhs, eq_comm, geom_mean_eq_arith_mean2_weighted_iff_pos hp hq hpq hX hY]
    constructor
    · intro hXY
      have hrpow : r ^ (d.toReal + 2) = 2 * lam / (d.toReal * a * omega_d) := by
        have hr_mul : r ^ d.toReal * r ^ (2 : ℝ) = r ^ (d.toReal + 2) := (Real.rpow_add hr _ _).symm
        have hr_inv : r ^ (-(2 : ℝ)) * r ^ (2 : ℝ) = 1 := by
          rw [← Real.rpow_add hr]; simp
        have hXY' : (lam / p) * r ^ (-(2 : ℝ)) = (a * omega_d / q) * r ^ d.toReal := hXY
        have h2 : lam / p = (a * omega_d / q) * r ^ (d.toReal + 2) := by
          calc lam / p = (lam / p) * (r ^ (-(2 : ℝ)) * r ^ (2 : ℝ)) := by rw [hr_inv, mul_one]
            _ = ((lam / p) * r ^ (-(2 : ℝ))) * r ^ (2 : ℝ) := by ring
            _ = ((a * omega_d / q) * r ^ d.toReal) * r ^ (2 : ℝ) := by rw [hXY']
            _ = (a * omega_d / q) * r ^ (d.toReal + 2) := by rw [mul_assoc, hr_mul]
        have hratio : (lam / p) / (a * omega_d / q) = 2 * lam / (d.toReal * a * omega_d) := by
          dsimp [p, q]; field_simp
        have haoq_ne : a * omega_d / q ≠ 0 := ne_of_gt (by positivity)
        rw [← hratio, h2, mul_div_cancel_left₀ _ haoq_ne]
      calc r = (r ^ (d.toReal + 2)) ^ ((1 : ℝ) / (d.toReal + 2)) := by
              rw [← Real.rpow_mul (le_of_lt hr), mul_one_div_cancel (ne_of_gt hd2_pos), Real.rpow_one]
        _ = optimalRadius d lam a omega_d := by rw [hrpow]; rfl
    · intro hr_eq
      subst hr_eq
      have hbase : 0 < 2 * lam / (d.toReal * a * omega_d) := by positivity
      have hr_pos : 0 < optimalRadius d lam a omega_d := Real.rpow_pos_of_pos hbase _
      have hrpow : (optimalRadius d lam a omega_d) ^ (d.toReal + 2) =
          2 * lam / (d.toReal * a * omega_d) := by
        dsimp [optimalRadius]
        rw [← Real.rpow_mul (le_of_lt hbase), one_div_mul_cancel (ne_of_gt hd2_pos), Real.rpow_one]
      have hr2_pos : 0 < (optimalRadius d lam a omega_d) ^ (2 : ℝ) := Real.rpow_pos_of_pos hr_pos _
      have hr_mul : (optimalRadius d lam a omega_d) ^ d.toReal *
          (optimalRadius d lam a omega_d) ^ (2 : ℝ) =
          (optimalRadius d lam a omega_d) ^ (d.toReal + 2) := (Real.rpow_add hr_pos _ _).symm
      have hr_inv : (optimalRadius d lam a omega_d) ^ (-(2 : ℝ)) *
          (optimalRadius d lam a omega_d) ^ (2 : ℝ) = 1 := by
        rw [← Real.rpow_add hr_pos]; simp
      dsimp [X, Y]
      apply mul_right_cancel₀ (ne_of_gt hr2_pos)
      rw [mul_assoc, hr_inv, mul_one, mul_assoc, hr_mul, hrpow]
      dsimp [p, q]
      field_simp

private lemma optimalEnergy_eq_closed (d : Dim) {lam a omega_d : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (homega : 0 < omega_d) :
    optimalEnergy d lam a omega_d = ballMinClosed d lam a omega_d := by
  have hd_pos : (0 : ℝ) < d.toReal := dim_toReal_pos d
  have hr_pos : 0 < optimalRadius d lam a omega_d :=
    Real.rpow_pos_of_pos (by positivity) _
  exact (ballEnergy_ge_closed d hlam ha homega hr_pos).2.mpr rfl

/-- Section 6.2 core: `r ↦ λ r^{-2} + a ω_d r^d` attains its strict unique global minimum on
`(0, ∞)` at `r_* = (2 λ / (d a ω_d))^{1 / (d + 2)}`. -/
theorem sec_6_2_ball_energy_unique_min
    (d : Dim) (lam a omega_d : ℝ) (hlam : 0 < lam) (ha : 0 < a) (homega : 0 < omega_d) :
    0 < optimalRadius d lam a omega_d ∧
    0 < optimalEnergy d lam a omega_d ∧
    (∀ r : ℝ, 0 < r → optimalEnergy d lam a omega_d ≤ ballEnergy d lam a omega_d r) ∧
    (∀ r : ℝ, 0 < r → ballEnergy d lam a omega_d r = optimalEnergy d lam a omega_d →
      r = optimalRadius d lam a omega_d) := by
  have hd_pos : (0 : ℝ) < d.toReal := dim_toReal_pos d
  have hr_pos : 0 < optimalRadius d lam a omega_d :=
    Real.rpow_pos_of_pos (by positivity) _
  have hcl := optimalEnergy_eq_closed d hlam ha homega
  have hE_pos : 0 < optimalEnergy d lam a omega_d := by
    unfold optimalEnergy ballEnergy
    have h1 : 0 < lam * (optimalRadius d lam a omega_d) ^ (-(2 : ℝ)) :=
      mul_pos hlam (Real.rpow_pos_of_pos hr_pos _)
    have h2 : 0 < a * omega_d * (optimalRadius d lam a omega_d) ^ d.toReal :=
      mul_pos (mul_pos ha homega) (Real.rpow_pos_of_pos hr_pos _)
    linarith
  refine ⟨hr_pos, hE_pos, ?_, ?_⟩
  · intro r hr
    rw [hcl]
    exact (ballEnergy_ge_closed d hlam ha homega hr).1
  · intro r hr heq
    rw [hcl] at heq
    exact (ballEnergy_ge_closed d hlam ha homega hr).2.mp heq

/-- Section 6.3 core: Exact scaling equivalence for two-hole continuum binding:
`optimalEnergy d (λ_1 + λ_2) a ω_d < 2 * optimalEnergy d λ_1 a ω_d ↔ 1 + λ_2 / λ_1 < 2^{1 + 2/d}`. -/
theorem sec_6_3_binding_criterion_iff
    (d : Dim) (lam1 lam2 a omega_d : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (ha : 0 < a) (homega : 0 < omega_d) :
    optimalEnergy d (lam1 + lam2) a omega_d < 2 * optimalEnergy d lam1 a omega_d ↔
      1 + lam2 / lam1 < (2 : ℝ) ^ (1 + 2 / d.toReal) := by
  rw [optimalEnergy_eq_closed d (by linarith) ha homega,
      optimalEnergy_eq_closed d h1 ha homega]
  have hd_pos : (0 : ℝ) < d.toReal := dim_toReal_pos d
  have hd2_pos : (0 : ℝ) < d.toReal + 2 := by linarith
  set p : ℝ := d.toReal / (d.toReal + 2)
  have hp_pos : 0 < p := by positivity
  have hK_pos : 0 < ((d.toReal + 2) / d.toReal) ^ p *
      ((d.toReal + 2) / 2) ^ ((2 : ℝ) / (d.toReal + 2)) *
      (a * omega_d) ^ ((2 : ℝ) / (d.toReal + 2)) := by
    have h1' : 0 < ((d.toReal + 2) / d.toReal) ^ p := Real.rpow_pos_of_pos (by positivity) _
    have h2' : 0 < ((d.toReal + 2) / 2) ^ ((2 : ℝ) / (d.toReal + 2)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h3' : 0 < (a * omega_d) ^ ((2 : ℝ) / (d.toReal + 2)) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  unfold ballMinClosed
  have hrew :
      (((d.toReal + 2) / d.toReal) ^ p * ((d.toReal + 2) / 2) ^ ((2 : ℝ) / (d.toReal + 2)) *
        (a * omega_d) ^ ((2 : ℝ) / (d.toReal + 2)) * (lam1 + lam2) ^ p <
      2 * (((d.toReal + 2) / d.toReal) ^ p * ((d.toReal + 2) / 2) ^ ((2 : ℝ) / (d.toReal + 2)) *
        (a * omega_d) ^ ((2 : ℝ) / (d.toReal + 2)) * lam1 ^ p)) ↔
      (lam1 + lam2) ^ p < 2 * lam1 ^ p := by
    constructor <;> intro h <;> nlinarith
  rw [hrew]
  have hdiv : (lam1 + lam2) ^ p < 2 * lam1 ^ p ↔ (1 + lam2 / lam1) ^ p < 2 := by
    have hlp : 0 < lam1 ^ p := Real.rpow_pos_of_pos h1 _
    have hfrac : (lam1 + lam2) / lam1 = 1 + lam2 / lam1 := by field_simp
    rw [← div_lt_iff₀ hlp, ← Real.div_rpow (by positivity) (le_of_lt h1), hfrac]
  rw [hdiv]
  have hp_inv : 1 + 2 / d.toReal = p⁻¹ := by dsimp [p]; field_simp
  rw [hp_inv]
  have hbase_pos : 0 < 1 + lam2 / lam1 := by positivity
  constructor
  · intro h
    calc 1 + lam2 / lam1
        = ((1 + lam2 / lam1) ^ p) ^ p⁻¹ := by
            rw [← Real.rpow_mul (le_of_lt hbase_pos), mul_inv_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]
      _ < (2 : ℝ) ^ p⁻¹ :=
            Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hbase_pos _)) h (inv_pos.mpr hp_pos)
  · intro h
    calc (1 + lam2 / lam1) ^ p
        < ((2 : ℝ) ^ p⁻¹) ^ p := Real.rpow_lt_rpow (le_of_lt hbase_pos) h hp_pos
      _ = 2 := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ (ne_of_gt hp_pos), Real.rpow_one]

/-! ### 2. Unconditional d = 2 Bessel strict binding certificate (§6.3) -/

private noncomputable def besselMag (ν m : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ (2 * m + ν) / ((Nat.factorial m : ℝ) * (Nat.factorial (m + ν) : ℝ))

private lemma besselTerm_eq (ν m : ℕ) (x : ℝ) :
    besselTerm ν m x = (-1 : ℝ) ^ m * besselMag ν m x := by
  unfold besselTerm besselMag
  ring

private lemma besselMag_nonneg {ν m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ besselMag ν m x := by
  unfold besselMag
  positivity

private lemma besselMag_ratio (ν m : ℕ) (x : ℝ) :
    besselMag ν (m + 1) x =
      besselMag ν m x * ((x / 2) ^ 2 / (((m + 1 : ℕ) : ℝ) * ((m + 1 + ν : ℕ) : ℝ))) := by
  unfold besselMag
  have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((m + 1 + ν).factorial : ℝ) = ((m + 1 + ν : ℕ) : ℝ) * ((m + ν).factorial : ℝ) := by
    have : m + 1 + ν = (m + ν) + 1 := by omega
    rw [this, Nat.factorial_succ]; push_cast; ring
  have hpow : (x / 2) ^ (2 * (m + 1) + ν) = (x / 2) ^ (2 * m + ν) * (x / 2) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hf1, hf2, hpow]
  have hm1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm2 : ((m + ν).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 1 + ν : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma besselTerm_summable (ν : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => besselTerm ν m x) := by
  simp_rw [besselTerm_eq]
  refine Summable.of_norm_bounded
    (g := fun m : ℕ => |x / 2| ^ ν * ((|x / 2| ^ 2) ^ m / (m.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial (|x / 2| ^ 2)).mul_left _
  · intro m
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    unfold besselMag
    have hden : 0 < (m.factorial : ℝ) * ((m + ν).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
    have hpow : |x / 2| ^ (2 * m + ν) = |x / 2| ^ ν * (|x / 2| ^ 2) ^ m := by
      rw [pow_add, pow_mul]; ring
    rw [hpow]
    have hfac1 : (1 : ℝ) ≤ ((m + ν).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + ν)
    have hfacm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hnum : 0 ≤ |x / 2| ^ ν * (|x / 2| ^ 2) ^ m := by positivity
    calc |x / 2| ^ ν * (|x / 2| ^ 2) ^ m / ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))
        ≤ |x / 2| ^ ν * (|x / 2| ^ 2) ^ m / ((m.factorial : ℝ) * 1) := by gcongr
      _ = |x / 2| ^ ν * ((|x / 2| ^ 2) ^ m / (m.factorial : ℝ)) := by ring

private lemma tsum_nat_even_add_odd {g : ℕ → ℝ} (hg : Summable g) :
    (∑' n, g n) = (∑' k, g (2 * k)) + (∑' k, g (2 * k + 1)) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1)
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := by
        rintro (k | k)
        · simp [Nat.mul_mod_right, Nat.mul_div_right k (by norm_num : 0 < 2)]
        · have h1 : (2 * k + 1) % 2 = 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          simp [h1, h2]
      right_inv := by
        intro n
        by_cases h : n % 2 = 0 <;> simp [h] <;> omega }
  have heven : Summable (fun k => g (2 * k)) := hg.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k => g (2 * k + 1)) := hg.comp_injective (fun _ _ h => by omega)
  have hsum_sum : HasSum (fun x : ℕ ⊕ ℕ => g (e x)) ((∑' k, g (2 * k)) + (∑' k, g (2 * k + 1))) :=
    HasSum.sum (f := fun x : ℕ ⊕ ℕ => g (e x)) heven.hasSum hodd.hasSum
  rw [← e.tsum_eq g]
  exact hsum_sum.tsum_eq

private lemma alt_series_lower_bound {a : ℕ → ℝ} (hsum : Summable (fun m => (-1 : ℝ) ^ m * a m))
    (M : ℕ) (hdec : ∀ k, a (2 * M + 2 * k + 1) ≤ a (2 * M + 2 * k)) :
    (∑ m ∈ Finset.range (2 * M), (-1 : ℝ) ^ m * a m) ≤ ∑' m, (-1 : ℝ) ^ m * a m := by
  rw [← hsum.sum_add_tsum_nat_add (2 * M)]
  have hshift : Summable (fun n => (-1 : ℝ) ^ (n + 2 * M) * a (n + 2 * M)) :=
    (summable_nat_add_iff (2 * M)).mpr hsum
  have heven : Summable (fun k => (-1 : ℝ) ^ (2 * k + 2 * M) * a (2 * k + 2 * M)) :=
    hshift.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k => (-1 : ℝ) ^ (2 * k + 1 + 2 * M) * a (2 * k + 1 + 2 * M)) :=
    hshift.comp_injective (fun _ _ h => by omega)
  rw [tsum_nat_even_add_odd hshift, ← heven.tsum_add hodd]
  have hnonneg : 0 ≤ ∑' k, ((-1 : ℝ) ^ (2 * k + 2 * M) * a (2 * k + 2 * M) +
      (-1 : ℝ) ^ (2 * k + 1 + 2 * M) * a (2 * k + 1 + 2 * M)) := by
    apply tsum_nonneg
    intro k
    have hp1 : (-1 : ℝ) ^ (2 * k + 2 * M) = 1 := by
      rw [show 2 * k + 2 * M = 2 * (k + M) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * k + 1 + 2 * M) = -1 := by
      rw [show 2 * k + 1 + 2 * M = 2 * (k + M) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hp1, hp2, one_mul, neg_one_mul,
        show 2 * k + 2 * M = 2 * M + 2 * k by omega,
        show 2 * k + 1 + 2 * M = 2 * M + 2 * k + 1 by omega]
    linarith [hdec k]
  linarith

private lemma alt_series_upper_bound {a : ℕ → ℝ} (hsum : Summable (fun m => (-1 : ℝ) ^ m * a m))
    (M : ℕ) (hdec : ∀ k, a (2 * M + 1 + 2 * k + 1) ≤ a (2 * M + 1 + 2 * k)) :
    (∑' m, (-1 : ℝ) ^ m * a m) ≤ ∑ m ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ m * a m := by
  rw [← hsum.sum_add_tsum_nat_add (2 * M + 1)]
  have hshift : Summable (fun n => (-1 : ℝ) ^ (n + (2 * M + 1)) * a (n + (2 * M + 1))) :=
    (summable_nat_add_iff (2 * M + 1)).mpr hsum
  have heven : Summable (fun k => (-1 : ℝ) ^ (2 * k + (2 * M + 1)) * a (2 * k + (2 * M + 1))) :=
    hshift.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k => (-1 : ℝ) ^ (2 * k + 1 + (2 * M + 1)) * a (2 * k + 1 + (2 * M + 1))) :=
    hshift.comp_injective (fun _ _ h => by omega)
  rw [tsum_nat_even_add_odd hshift, ← heven.tsum_add hodd]
  have hnonpos : ∑' k, ((-1 : ℝ) ^ (2 * k + (2 * M + 1)) * a (2 * k + (2 * M + 1)) +
      (-1 : ℝ) ^ (2 * k + 1 + (2 * M + 1)) * a (2 * k + 1 + (2 * M + 1))) ≤ 0 := by
    apply tsum_nonpos
    intro k
    have hp1 : (-1 : ℝ) ^ (2 * k + (2 * M + 1)) = -1 := by
      rw [show 2 * k + (2 * M + 1) = 2 * (k + M) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * k + 1 + (2 * M + 1)) = 1 := by
      rw [show 2 * k + 1 + (2 * M + 1) = 2 * (k + M + 1) by omega, pow_mul]; norm_num
    rw [hp1, hp2, neg_one_mul, one_mul,
        show 2 * k + (2 * M + 1) = 2 * M + 1 + 2 * k by omega,
        show 2 * k + 1 + (2 * M + 1) = 2 * M + 1 + 2 * k + 1 by omega]
    linarith [hdec k]
  linarith

private lemma besselJ1_pos_on_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ (240 : ℝ) / 100) :
    0 < besselJ 1 x := by
  have hsum : Summable (fun m => (-1 : ℝ) ^ m * besselMag 1 m x) := by
    simpa only [besselTerm_eq] using besselTerm_summable 1 x
  have hdec : ∀ k, besselMag 1 (2 * 1 + 2 * k + 1) x ≤ besselMag 1 (2 * 1 + 2 * k) x := by
    intro k
    rw [besselMag_ratio]
    have hmag : 0 ≤ besselMag 1 (2 * 1 + 2 * k) x := besselMag_nonneg (le_of_lt hx0)
    have hfac : (x / 2) ^ 2 / (((2 * 1 + 2 * k + 1 : ℕ) : ℝ) * ((2 * 1 + 2 * k + 1 + 1 : ℕ) : ℝ)) ≤ 1 := by
      have hx2 : (x / 2) ^ 2 ≤ ((240 : ℝ) / 200) ^ 2 := by nlinarith
      have hd1 : (3 : ℝ) ≤ ((2 * 1 + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * 1 + 2 * k + 1)
      have hd2 : (4 : ℝ) ≤ ((2 * 1 + 2 * k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * 1 + 2 * k + 1 + 1)
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_le_of_le_one_right hmag hfac
  have hlb := alt_series_lower_bound hsum 1 hdec
  have hsum2 : (∑ m ∈ Finset.range 2, (-1 : ℝ) ^ m * besselMag 1 m x) =
      (x / 2) * (1 - (x / 2) ^ 2 / 2) := by
    simp [Finset.sum_range_succ, besselMag]
    ring
  have hpos : 0 < (x / 2) * (1 - (x / 2) ^ 2 / 2) := by
    have h1 : 0 < x / 2 := by linarith
    have h2 : 0 < 1 - (x / 2) ^ 2 / 2 := by nlinarith
    exact mul_pos h1 h2
  have hJ : besselJ 1 x = ∑' m, (-1 : ℝ) ^ m * besselMag 1 m x := by
    unfold besselJ; simp_rw [besselTerm_eq]
  linarith

private lemma besselJ0_at_240_pos : 0 < besselJ 0 ((240 : ℝ) / 100) := by
  have hsum : Summable (fun m => (-1 : ℝ) ^ m * besselMag 0 m ((240 : ℝ) / 100)) := by
    simpa only [besselTerm_eq] using besselTerm_summable 0 ((240 : ℝ) / 100)
  have hdec : ∀ k, besselMag 0 (2 * 5 + 2 * k + 1) ((240 : ℝ) / 100) ≤
      besselMag 0 (2 * 5 + 2 * k) ((240 : ℝ) / 100) := by
    intro k
    rw [besselMag_ratio]
    have hmag : 0 ≤ besselMag 0 (2 * 5 + 2 * k) ((240 : ℝ) / 100) := besselMag_nonneg (by norm_num)
    have hfac : (((240 : ℝ) / 100) / 2) ^ 2 /
        (((2 * 5 + 2 * k + 1 : ℕ) : ℝ) * ((2 * 5 + 2 * k + 1 + 0 : ℕ) : ℝ)) ≤ 1 := by
      have hd1 : (11 : ℝ) ≤ ((2 * 5 + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ 2 * 5 + 2 * k + 1)
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_le_of_le_one_right hmag hfac
  have hlb := alt_series_lower_bound hsum 5 hdec
  have hpos : (0 : ℝ) < ∑ m ∈ Finset.range 10, (-1 : ℝ) ^ m * besselMag 0 m ((240 : ℝ) / 100) := by
    simp [Finset.sum_range_succ, besselMag, Nat.factorial]
    norm_num
  have hJ : besselJ 0 ((240 : ℝ) / 100) = ∑' m, (-1 : ℝ) ^ m * besselMag 0 m ((240 : ℝ) / 100) := by
    unfold besselJ; simp_rw [besselTerm_eq]
  linarith

private lemma besselJ1_at_384_neg : besselJ 1 ((384 : ℝ) / 100) < 0 := by
  have hsum : Summable (fun m => (-1 : ℝ) ^ m * besselMag 1 m ((384 : ℝ) / 100)) := by
    simpa only [besselTerm_eq] using besselTerm_summable 1 ((384 : ℝ) / 100)
  have hdec : ∀ k, besselMag 1 (2 * 5 + 1 + 2 * k + 1) ((384 : ℝ) / 100) ≤
      besselMag 1 (2 * 5 + 1 + 2 * k) ((384 : ℝ) / 100) := by
    intro k
    rw [besselMag_ratio]
    have hmag : 0 ≤ besselMag 1 (2 * 5 + 1 + 2 * k) ((384 : ℝ) / 100) := besselMag_nonneg (by norm_num)
    have hfac : (((384 : ℝ) / 100) / 2) ^ 2 /
        (((2 * 5 + 1 + 2 * k + 1 : ℕ) : ℝ) * ((2 * 5 + 1 + 2 * k + 1 + 1 : ℕ) : ℝ)) ≤ 1 := by
      have hd1 : (12 : ℝ) ≤ ((2 * 5 + 1 + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ 2 * 5 + 1 + 2 * k + 1)
      have hd2 : (13 : ℝ) ≤ ((2 * 5 + 1 + 2 * k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ 2 * 5 + 1 + 2 * k + 1 + 1)
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_le_of_le_one_right hmag hfac
  have hub := alt_series_upper_bound hsum 5 hdec
  have hneg : (∑ m ∈ Finset.range 11, (-1 : ℝ) ^ m * besselMag 1 m ((384 : ℝ) / 100)) < 0 := by
    simp [Finset.sum_range_succ, besselMag, Nat.factorial]
    norm_num
  have hJ : besselJ 1 ((384 : ℝ) / 100) = ∑' m, (-1 : ℝ) ^ m * besselMag 1 m ((384 : ℝ) / 100) := by
    unfold besselJ; simp_rw [besselTerm_eq]
  linarith

private lemma hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  let t : Set ℝ := Set.Ioo (-R) R
  let g : ℕ → ℝ → ℝ := fun m y => besselTerm 0 m y
  let g' : ℕ → ℝ → ℝ := fun m y =>
    match m with
    | 0 => 0
    | k + 1 => -besselTerm 1 k y
  let u : ℕ → ℝ := fun m =>
    match m with
    | 0 => 0
    | k + 1 => (R / 2) * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs := (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (R / 2)
    simpa [u, mul_div_assoc] using hs
  have hg : ∀ m y, y ∈ t → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    cases m with
    | zero =>
      have hconst : g 0 = fun _ => (1 : ℝ) := by
        funext z; simp [g, besselTerm]
      rw [hconst]
      exact hasDerivAt_const y (1 : ℝ)
    | succ k =>
      have hpow : HasDerivAt (fun z : ℝ => (z / 2) ^ (2 * (k + 1)))
          (((2 * (k + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (k + 1) - 1) * (1 / 2)) y := by
        have h1 : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := by
          simpa using (hasDerivAt_id y).div_const (2 : ℝ)
        have h2 := (hasDerivAt_pow (2 * (k + 1)) (y / 2)).comp y h1
        simpa [Function.comp_def, mul_assoc] using h2
      have hsc := (hpow.const_mul ((-1 : ℝ) ^ (k + 1))).div_const
        (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ))
      have hval : (-1 : ℝ) ^ (k + 1) *
          (((2 * (k + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (k + 1) - 1) * (1 / 2)) /
          (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) = g' (k + 1) y := by
        dsimp [g', besselTerm]
        have hf : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfk1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        rw [hexp, pow_succ, hf]
        push_cast
        field_simp
      have hfun : g (k + 1) = fun z => (-1 : ℝ) ^ (k + 1) * (z / 2) ^ (2 * (k + 1)) /
          (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
        funext z; simp [g, besselTerm]
      rw [hfun, ← hval]
      exact hsc
  have hg' : ∀ m y, y ∈ t → ‖g' m y‖ ≤ u m := by
    intro m y hy
    cases m with
    | zero => simp [g', u]
    | succ k =>
      dsimp [g', u, besselTerm]
      have hden : 0 < (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by positivity
      rw [abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_pow, abs_of_pos hden]
      have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
      have hy2 : |y / 2| ≤ R / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hpow : |y / 2| ^ (2 * k + 1) ≤ (R / 2) * ((R / 2) ^ 2) ^ k := by
        calc |y / 2| ^ (2 * k + 1)
            ≤ (R / 2) ^ (2 * k + 1) := pow_le_pow_left₀ (abs_nonneg _) hy2 _
          _ = (R / 2) * ((R / 2) ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
      have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      have hfk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc |y / 2| ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
          ≤ (R / 2) * ((R / 2) ^ 2) ^ k / ((k.factorial : ℝ) * 1) := by gcongr
        _ = (R / 2) * ((R / 2) ^ 2) ^ k / (k.factorial : ℝ) := by ring
  have hx_mem : x ∈ t := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected (y₀ := (0 : ℝ)) (y := x) hu isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected hg hg'
    ⟨by linarith, hR_pos⟩ (besselTerm_summable 0 0) hx_mem
  have hsum_deriv : (∑' m, g' m x) = -besselJ 1 x := by
    have hsg' : Summable (fun m => g' m x) :=
      Summable.of_norm_bounded hu (fun m => hg' m x hx_mem)
    rw [hsg'.tsum_eq_zero_add]
    simp only [g', zero_add, tsum_neg, besselJ]
  have hfun_eq : (fun z => ∑' m, g m z) = besselJ 0 := rfl
  rw [hfun_eq, hsum_deriv] at hderiv
  exact hderiv

private lemma continuous_besselJ (ν : ℕ) : Continuous (besselJ ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  let u : ℕ → ℝ := fun m => (R / 2) ^ ν * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left _
  have hcontRestr : Continuous (fun y : Set.Ioo (-R) R => besselJ ν y.1) := by
    apply continuous_tsum (u := u)
    · intro m
      unfold besselTerm
      fun_prop
    · exact hu
    · intro m y
      unfold besselTerm
      have hden : 0 < (m.factorial : ℝ) * ((m + ν).factorial : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_pow, abs_of_pos hden]
      have hyR : |y.1| ≤ R := le_of_lt (abs_lt.mpr y.2)
      have hy2 : |y.1 / 2| ≤ R / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hpow : |y.1 / 2| ^ (2 * m + ν) ≤ (R / 2) ^ ν * ((R / 2) ^ 2) ^ m := by
        calc |y.1 / 2| ^ (2 * m + ν)
            ≤ (R / 2) ^ (2 * m + ν) := pow_le_pow_left₀ (abs_nonneg _) hy2 _
          _ = (R / 2) ^ ν * ((R / 2) ^ 2) ^ m := by rw [pow_add, pow_mul]; ring
      have hfac1 : (1 : ℝ) ≤ ((m + ν).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + ν)
      have hfm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      calc |y.1 / 2| ^ (2 * m + ν) / ((m.factorial : ℝ) * ((m + ν).factorial : ℝ))
          ≤ (R / 2) ^ ν * ((R / 2) ^ 2) ^ m / ((m.factorial : ℝ) * 1) := by gcongr
        _ = u m := by dsimp [u]; ring
  have hcontOn : ContinuousOn (besselJ ν) (Set.Ioo (-R) R) :=
    continuousOn_iff_continuous_domRestrict.mpr hcontRestr
  exact hcontOn.continuousAt
    (isOpen_Ioo.mem_nhds ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)

/-- Section 6.3 core (2D Bessel strict binding): `J_0 > 0` on `[0, 2.40]`, `J_1 > 0` on `(0, 2.40]`,
`J_1(3.84) < 0`, hence `J_1` has a root in `(2.40, 3.84)`, and every `j_{0,1} > 2.40`,
`0 < j_{1,1} < 3.84` obeys `1 + (j_{1,1} / j_{0,1})^2 < 2^{1 + 2/2} = 4`. -/
theorem sec_6_3_bessel_2d_binding_strict :
    (∀ x : ℝ, 0 ≤ x → x ≤ (240 : ℝ) / 100 → 0 < besselJ 0 x) ∧
    (∀ x : ℝ, 0 < x → x ≤ (240 : ℝ) / 100 → 0 < besselJ 1 x) ∧
    besselJ 1 ((384 : ℝ) / 100) < 0 ∧
    (∃ y : ℝ, (240 : ℝ) / 100 < y ∧ y < (384 : ℝ) / 100 ∧ besselJ 1 y = 0) ∧
    (∀ j01 j11 : ℝ, (240 : ℝ) / 100 < j01 → 0 < j11 → j11 < (384 : ℝ) / 100 →
      1 + j11 ^ 2 / j01 ^ 2 < (2 : ℝ) ^ (1 + 2 / Dim.d2.toReal)) := by
  refine ⟨?_, fun x hx0 hx1 => besselJ1_pos_on_Ioc hx0 hx1, besselJ1_at_384_neg, ?_, ?_⟩
  · intro x hx0 hx1
    rcases eq_or_lt_of_le hx1 with rfl | hxlt
    · exact besselJ0_at_240_pos
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (besselJ 0) (fun y => -besselJ 1 y) hxlt
        (fun y _ => (hasDerivAt_besselJ0 y).continuousAt.continuousWithinAt)
        (fun y _ => hasDerivAt_besselJ0 y)
      have hc_pos : 0 < besselJ 1 c := besselJ1_pos_on_Ioc (lt_of_le_of_lt hx0 hc.1) (le_of_lt hc.2)
      have hdx : 0 < (240 : ℝ) / 100 - x := by linarith
      have hdiff : besselJ 0 ((240 : ℝ) / 100) - besselJ 0 x < 0 := by
        have hmul := (eq_div_iff (ne_of_gt hdx)).mp hslope
        nlinarith
      linarith [besselJ0_at_240_pos]
  · have hpos : 0 < besselJ 1 ((240 : ℝ) / 100) := besselJ1_pos_on_Ioc (by norm_num) le_rfl
    have hneg : besselJ 1 ((384 : ℝ) / 100) < 0 := besselJ1_at_384_neg
    have hsub := intermediate_value_Icc' (by norm_num : (240 : ℝ) / 100 ≤ (384 : ℝ) / 100)
      (continuous_besselJ 1).continuousOn
    obtain ⟨y, hy_mem, hy_zero⟩ := hsub ⟨le_of_lt hneg, le_of_lt hpos⟩
    exact ⟨y, lt_of_le_of_ne hy_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hy_mem.2 (by rintro rfl; linarith), hy_zero⟩
  · intro j01 j11 hj01 hj11_pos hj11_ub
    have hexp : 1 + 2 / Dim.d2.toReal = (2 : ℝ) := by norm_num [Dim.toReal]
    rw [hexp]
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h22, ← div_pow]
    have hj01_pos : 0 < j01 := by linarith
    have hratio : j11 / j01 < ((384 : ℝ) / 100) / ((240 : ℝ) / 100) := by
      have h1 : j11 / j01 < ((384 : ℝ) / 100) / j01 := div_lt_div_of_pos_right hj11_ub hj01_pos
      have h2 : ((384 : ℝ) / 100) / j01 < ((384 : ℝ) / 100) / ((240 : ℝ) / 100) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hj01
      linarith
    have hratio_pos : 0 < j11 / j01 := div_pos hj11_pos hj01_pos
    have hnum : (1 : ℝ) + (((384 : ℝ) / 100) / ((240 : ℝ) / 100)) ^ 2 < 4 := by norm_num
    nlinarith

/-! ### 3. Unconditional d = 3 spherical Bessel strict binding certificate (§6.3) -/

/-- Section 6.3 core (3D spherical Bessel strict binding): `sin π - π cos π > 0` and
`sin(4.50) - 4.50 cos(4.50) < 0`, hence there exists a root `k_{1,1} ∈ (π, 4.50)`, and every
`0 < k_{1,1} < 4.50` obeys `1 + (k_{1,1} / π)^2 < 2^{1 + 2/3}`. -/
theorem sec_6_3_spherical_bessel_3d_binding_strict :
    0 < sphericalBesselFn Real.pi ∧
    sphericalBesselFn ((450 : ℝ) / 100) < 0 ∧
    (∃ k11 : ℝ, Real.pi < k11 ∧ k11 < (450 : ℝ) / 100 ∧ sphericalBesselFn k11 = 0) ∧
    (∀ k11 : ℝ, 0 < k11 → k11 < (450 : ℝ) / 100 →
      1 + k11 ^ 2 / Real.pi ^ 2 < (2 : ℝ) ^ (1 + 2 / Dim.d3.toReal)) := by
  have hg_pi : 0 < sphericalBesselFn Real.pi := by
    unfold sphericalBesselFn
    rw [Real.sin_pi, Real.cos_pi]
    linarith [Real.pi_pos]
  have hg_end : sphericalBesselFn ((450 : ℝ) / 100) < 0 := by
    set t : ℝ := 3 * Real.pi / 2 - (450 : ℝ) / 100
    have ht_pos : 0 < t := by dsimp [t]; linarith [Real.pi_gt_d4]
    have ht_ub : t < 0.2124 := by dsimp [t]; linarith [Real.pi_lt_d4]
    have harg : (450 : ℝ) / 100 = (Real.pi / 2 - t) + Real.pi := by dsimp [t]; ring
    have hsin : Real.sin ((450 : ℝ) / 100) = -Real.cos t := by
      rw [harg, Real.sin_add_pi, Real.sin_pi_div_two_sub]
    have hcos : Real.cos ((450 : ℝ) / 100) = -Real.sin t := by
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_two_sub]
    have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    have hsin_ub : Real.sin t ≤ t := Real.sin_le (le_of_lt ht_pos)
    unfold sphericalBesselFn
    rw [hsin, hcos]
    nlinarith
  refine ⟨hg_pi, hg_end, ?_, ?_⟩
  · have hpi_lt : Real.pi < (450 : ℝ) / 100 := by linarith [Real.pi_lt_d4]
    have hcont : ContinuousOn sphericalBesselFn (Set.Icc Real.pi ((450 : ℝ) / 100)) := by
      unfold sphericalBesselFn; fun_prop
    obtain ⟨k11, hk_mem, hk_zero⟩ :=
      intermediate_value_Icc' (le_of_lt hpi_lt) hcont ⟨le_of_lt hg_end, le_of_lt hg_pi⟩
    exact ⟨k11, lt_of_le_of_ne hk_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hk_mem.2 (by rintro rfl; linarith), hk_zero⟩
  · intro k11 hk_pos hk_ub
    rw [← div_pow]
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hratio : k11 / Real.pi < ((450 : ℝ) / 100) / 3.1415 := by
      have h1 : k11 / Real.pi < ((450 : ℝ) / 100) / Real.pi :=
        div_lt_div_of_pos_right hk_ub Real.pi_pos
      have h2 : ((450 : ℝ) / 100) / Real.pi < ((450 : ℝ) / 100) / 3.1415 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
      linarith
    have hratio_pos : 0 < k11 / Real.pi := div_pos hk_pos Real.pi_pos
    have hcube : (1 + (k11 / Real.pi) ^ 2) ^ 3 < (32 : ℝ) := by
      have hsq : (k11 / Real.pi) ^ 2 < (((450 : ℝ) / 100) / 3.1415) ^ 2 := by nlinarith
      have hbase : 1 + (k11 / Real.pi) ^ 2 < 1 + (((450 : ℝ) / 100) / 3.1415) ^ 2 := by linarith
      have hnum : (1 + (((450 : ℝ) / 100) / 3.1415) ^ 2) ^ 3 < (32 : ℝ) := by norm_num
      have hpos : 0 ≤ 1 + (k11 / Real.pi) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 + (k11 / Real.pi) ^ 2)]
    have hexp : 1 + 2 / Dim.d3.toReal = (5 : ℝ) / 3 := by norm_num [Dim.toReal]
    rw [hexp]
    have h32 : (2 : ℝ) ^ ((5 : ℝ) / 3) = (32 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h25 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      rw [h25, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h32]
    have hpos : 0 ≤ 1 + (k11 / Real.pi) ^ 2 := by positivity
    calc 1 + (k11 / Real.pi) ^ 2
        = ((1 + (k11 / Real.pi) ^ 2) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hpos]; norm_num
      _ = ((1 + (k11 / Real.pi) ^ 2) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
            have h3 : (1 + (k11 / Real.pi) ^ 2) ^ (3 : ℝ) = (1 + (k11 / Real.pi) ^ 2) ^ (3 : ℕ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [h3]
      _ < (32 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (by positivity) hcube (by norm_num)

private lemma besselJ0_at_3_neg : besselJ 0 3 < 0 := by
  have hsum : Summable (fun m => (-1 : ℝ) ^ m * besselMag 0 m 3) := by
    simpa only [besselTerm_eq] using besselTerm_summable 0 3
  have hdec : ∀ k, besselMag 0 (2 * 2 + 1 + 2 * k + 1) 3 ≤
      besselMag 0 (2 * 2 + 1 + 2 * k) 3 := by
    intro k
    rw [besselMag_ratio]
    have hmag : 0 ≤ besselMag 0 (2 * 2 + 1 + 2 * k) 3 := besselMag_nonneg (by norm_num)
    have hfac : ((3 : ℝ) / 2) ^ 2 /
        (((2 * 2 + 1 + 2 * k + 1 : ℕ) : ℝ) * ((2 * 2 + 1 + 2 * k + 1 + 0 : ℕ) : ℝ)) ≤ 1 := by
      have hd1 : (6 : ℝ) ≤ ((2 * 2 + 1 + 2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 ≤ 2 * 2 + 1 + 2 * k + 1)
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_le_of_le_one_right hmag hfac
  have hub := alt_series_upper_bound hsum 2 hdec
  have hneg : (∑ m ∈ Finset.range 5, (-1 : ℝ) ^ m * besselMag 0 m 3) < 0 := by
    simp [Finset.sum_range_succ, besselMag, Nat.factorial]
    norm_num
  have hJ : besselJ 0 3 = ∑' m, (-1 : ℝ) ^ m * besselMag 0 m 3 := by
    unfold besselJ; simp_rw [besselTerm_eq]
  linarith

/-- Existence of the first positive zeros `j_{0,1}` of `J_0` and `j_{1,1}` of `J_1`, used to
construct the concrete consistency witness in `ModelWitness`. -/
theorem bessel_2d_first_zeros_exist :
    ∃ j01 j11 : ℝ, 0 < j01 ∧ 0 < j11 ∧
      (∀ x : ℝ, 0 ≤ x → x < j01 → 0 < besselJ 0 x) ∧ besselJ 0 j01 = 0 ∧
      besselJ 1 j11 = 0 ∧ (∀ y : ℝ, 0 < y → besselJ 1 y = 0 → j11 ≤ y) := by
  have hb := sec_6_3_bessel_2d_binding_strict
  let S0 : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ 3 ∧ besselJ 0 x = 0}
  have hS0_ne : S0.Nonempty := by
    have hsub := intermediate_value_Icc' (by norm_num : (240 : ℝ) / 100 ≤ 3)
      (continuous_besselJ 0).continuousOn
    obtain ⟨x, hx_mem, hx0⟩ := hsub ⟨le_of_lt besselJ0_at_3_neg, le_of_lt besselJ0_at_240_pos⟩
    exact ⟨x, by linarith [hx_mem.1], hx_mem.2, hx0⟩
  have hS0_bdd : BddBelow S0 := ⟨0, fun _ hx => hx.1⟩
  have hS0_closed : IsClosed S0 := by
    have h1 : IsClosed (Set.Icc (0 : ℝ) 3) := isClosed_Icc
    have h2 : IsClosed {x : ℝ | besselJ 0 x = 0} :=
      isClosed_eq (continuous_besselJ 0) continuous_const
    convert h1.inter h2 using 1
    ext x; simp [S0, Set.mem_Icc, and_assoc]
  let j01 : ℝ := sInf S0
  have hj01_mem : j01 ∈ S0 := hS0_closed.csInf_mem hS0_ne hS0_bdd
  have hj01_pos : 0 < j01 := by
    by_contra hle
    push Not at hle
    have hpos := hb.1 j01 hj01_mem.1 (by linarith)
    linarith [hj01_mem.2.2]
  have hj01_lt_pos : ∀ x : ℝ, 0 ≤ x → x < j01 → 0 < besselJ 0 x := by
    intro x hx0 hxlt
    by_contra hle
    push Not at hle
    have h0_pos : 0 < besselJ 0 0 := hb.1 0 le_rfl (by norm_num)
    have hsub := intermediate_value_Icc' hx0 (continuous_besselJ 0).continuousOn
    obtain ⟨z, hz_mem, hz0⟩ := hsub ⟨hle, le_of_lt h0_pos⟩
    have hz_in : z ∈ S0 := ⟨hz_mem.1, le_trans hz_mem.2 (le_trans (le_of_lt hxlt) hj01_mem.2.1), hz0⟩
    have hle_z : j01 ≤ z := csInf_le hS0_bdd hz_in
    linarith [hz_mem.2]
  let S1 : Set ℝ := {y : ℝ | (240 : ℝ) / 100 ≤ y ∧ y ≤ (384 : ℝ) / 100 ∧ besselJ 1 y = 0}
  have hS1_ne : S1.Nonempty := by
    obtain ⟨y, hy1, hy2, hy0⟩ := hb.2.2.2.1
    exact ⟨y, le_of_lt hy1, le_of_lt hy2, hy0⟩
  have hS1_bdd : BddBelow S1 := ⟨(240 : ℝ) / 100, fun _ hy => hy.1⟩
  have hS1_closed : IsClosed S1 := by
    have h1 : IsClosed (Set.Icc ((240 : ℝ) / 100) ((384 : ℝ) / 100)) := isClosed_Icc
    have h2 : IsClosed {y : ℝ | besselJ 1 y = 0} :=
      isClosed_eq (continuous_besselJ 1) continuous_const
    convert h1.inter h2 using 1
    ext y; simp [S1, Set.mem_Icc, and_assoc]
  let j11 : ℝ := sInf S1
  have hj11_mem : j11 ∈ S1 := hS1_closed.csInf_mem hS1_ne hS1_bdd
  have hj11_pos : 0 < j11 := by linarith [hj11_mem.1]
  have hj11_min : ∀ y : ℝ, 0 < y → besselJ 1 y = 0 → j11 ≤ y := by
    intro y hy_pos hy0
    have hy_gt : (240 : ℝ) / 100 < y := by
      by_contra hle
      push Not at hle
      have hpos := hb.2.1 y hy_pos hle
      linarith
    rcases le_or_gt y ((384 : ℝ) / 100) with hle | hgt
    · exact csInf_le hS1_bdd ⟨le_of_lt hy_gt, hle, hy0⟩
    · linarith [hj11_mem.2.1]
  exact ⟨j01, j11, hj01_pos, hj11_pos, hj01_lt_pos, hj01_mem.2.2, hj11_mem.2.2, hj11_min⟩

end HubbardCoexistence.Proofs
