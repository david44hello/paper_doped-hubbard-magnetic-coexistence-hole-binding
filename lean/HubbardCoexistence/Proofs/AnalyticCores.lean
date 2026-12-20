-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HubbardCoexistence.Proofs

open scoped BigOperators

/-- Lemma 4.1 core: Cauchy-Schwarz absorption `C U^{-1} √(n M) ≤ (U / 8) M + 2 C^2 n / U^3`. -/
theorem sec_4_1_commutator_cs_absorb
    (C U n M : ℝ) (hU : 0 < U) (hn : 0 ≤ n) (hM : 0 ≤ M) :
    C * U⁻¹ * Real.sqrt (n * M) ≤ (U / 8) * M + 2 * C ^ 2 * n / U ^ 3 := by
  have hU3 : 0 < 8 * U ^ 3 := by positivity
  rw [Real.sqrt_mul hn M]
  have hsq : 0 ≤ (U ^ 2 * Real.sqrt M - 4 * C * Real.sqrt n) ^ 2 := sq_nonneg _
  have hsqrtM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hsqrtn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn
  have hmul : 8 * U ^ 3 * (C * U⁻¹ * (Real.sqrt n * Real.sqrt M)) ≤
      8 * U ^ 3 * ((U / 8) * M + 2 * C ^ 2 * n / U ^ 3) := by
    have h1 : 8 * U ^ 3 * (C * U⁻¹ * (Real.sqrt n * Real.sqrt M)) =
        8 * C * U ^ 2 * (Real.sqrt n * Real.sqrt M) := by
      field_simp
    have h2 : 8 * U ^ 3 * ((U / 8) * M + 2 * C ^ 2 * n / U ^ 3) =
        U ^ 4 * M + 16 * C ^ 2 * n := by
      field_simp
      ring
    rw [h1, h2]
    have hexp : (U ^ 2 * Real.sqrt M - 4 * C * Real.sqrt n) ^ 2 =
        U ^ 4 * (Real.sqrt M ^ 2) - 8 * C * U ^ 2 * (Real.sqrt n * Real.sqrt M) +
          16 * C ^ 2 * (Real.sqrt n ^ 2) := by ring
    rw [hexp, hsqrtM, hsqrtn] at hsq
    linarith
  exact le_of_mul_le_mul_left hmul hU3

/-- Section 4.2 core: Single-site defect reset inequality `U p / 2 ≤ 2 K √p` implies
`p ≤ 16 K^2 / U^2` and `2 K √p ≤ 8 K^2 / U`. -/
theorem sec_4_2_reset_defect_bound
    (U K p : ℝ) (hU : 0 < U) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hreset : U * p / 2 ≤ 2 * K * Real.sqrt p) :
    p ≤ 16 * K ^ 2 / U ^ 2 ∧ 2 * K * Real.sqrt p ≤ 8 * K ^ 2 / U := by
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have hsp_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsp_le : Real.sqrt p ≤ 4 * K / U := by
    rcases eq_or_lt_of_le hsp_nonneg with h0 | hpos
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hU]
      have h1 : Real.sqrt p * (Real.sqrt p * U) ≤ Real.sqrt p * (4 * K) := by
        nlinarith [hsq]
      exact le_of_mul_le_mul_left h1 hpos
  constructor
  · calc p = Real.sqrt p ^ 2 := hsq.symm
      _ ≤ (4 * K / U) ^ 2 := by nlinarith
      _ = 16 * K ^ 2 / U ^ 2 := by ring
  · calc 2 * K * Real.sqrt p ≤ 2 * K * (4 * K / U) := by
          exact mul_le_mul_of_nonneg_left hsp_le (by positivity)
      _ = 8 * K ^ 2 / U := by ring

/-- Proposition 4.3 core: Choosing `ℓ = ⌈U^{1/(d+1)}⌉` bounds the localization-rotation error
`ℓ^{-2} + ℓ^{d-1}/U + ℓ^d/U^2 + 1/U` by `14 U^{-2/(d+1)}` for all `U ≥ 1`. -/
theorem sec_4_3_sparse_scale_opt (d : Dim) (U : ℝ) (hU : 1 ≤ U) :
    let ell : ℝ := ((Nat.ceil (U ^ ((1 : ℝ) / (d.toReal + 1))) : ℕ) : ℝ)
    1 ≤ ell ∧
    ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U ≤
      14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  intro ell
  have hUpos : 0 < U := by linarith
  have hd_pos : 0 < d.toReal + 1 := by cases d <;> norm_num [Dim.toReal]
  have hx_ge1 : 1 ≤ U ^ ((1 : ℝ) / (d.toReal + 1)) := by
    exact Real.one_le_rpow hU (by positivity)
  have hx_pos : 0 < U ^ ((1 : ℝ) / (d.toReal + 1)) := by linarith
  have hx_le_ell : U ^ ((1 : ℝ) / (d.toReal + 1)) ≤ ell := Nat.le_ceil _
  have hell_ge1 : 1 ≤ ell := le_trans hx_ge1 hx_le_ell
  have hell_pos : 0 < ell := by linarith
  have hell_le_2x : ell ≤ 2 * U ^ ((1 : ℝ) / (d.toReal + 1)) := by
    have hlt : ell < U ^ ((1 : ℝ) / (d.toReal + 1)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨hell_ge1, ?_⟩
  have hterm1 : ell ^ (-(2 : ℝ)) ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    calc ell ^ (-(2 : ℝ))
        ≤ (U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (-(2 : ℝ)) := by
          exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le_ell (by norm_num)
      _ = U ^ (((1 : ℝ) / (d.toReal + 1)) * (-(2 : ℝ))) := by
          rw [← Real.rpow_mul (le_of_lt hUpos)]
      _ = U ^ (-(2 : ℝ) / (d.toReal + 1)) := by ring_nf
  have hterm4 : 1 / U ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hU
    cases d <;> norm_num [Dim.toReal]
  have hterm2 : ell ^ (d.toReal - 1) / U ≤
      (2 : ℝ) ^ (d.toReal - 1) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    have hd1_nonneg : 0 ≤ d.toReal - 1 := by cases d <;> norm_num [Dim.toReal]
    have hpow : ell ^ (d.toReal - 1) ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (d.toReal - 1) :=
      Real.rpow_le_rpow (le_of_lt hell_pos) hell_le_2x hd1_nonneg
    calc ell ^ (d.toReal - 1) / U
        ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (d.toReal - 1) / U :=
          div_le_div_of_nonneg_right hpow (le_of_lt hUpos)
      _ = (2 : ℝ) ^ (d.toReal - 1) *
            ((U ^ ((1 : ℝ) / (d.toReal + 1))) ^ (d.toReal - 1) * U ^ (-(1 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos), div_eq_mul_inv,
              ← Real.rpow_neg_one, mul_assoc]
      _ = (2 : ℝ) ^ (d.toReal - 1) * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
          rw [← Real.rpow_mul (le_of_lt hUpos), ← Real.rpow_add hUpos]
          congr 2
          cases d <;> norm_num [Dim.toReal]
  have hterm3 : ell ^ d.toReal / U ^ 2 ≤
      (2 : ℝ) ^ d.toReal * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
    have hd0_nonneg : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
    have hpow : ell ^ d.toReal ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ d.toReal :=
      Real.rpow_le_rpow (le_of_lt hell_pos) hell_le_2x hd0_nonneg
    have hU2_pos : 0 < U ^ 2 := by positivity
    calc ell ^ d.toReal / U ^ 2
        ≤ (2 * U ^ ((1 : ℝ) / (d.toReal + 1))) ^ d.toReal / U ^ 2 :=
          div_le_div_of_nonneg_right hpow (le_of_lt hU2_pos)
      _ = (2 : ℝ) ^ d.toReal *
            ((U ^ ((1 : ℝ) / (d.toReal + 1))) ^ d.toReal * U ^ (-(2 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hx_pos), div_eq_mul_inv]
          have hinv : (U ^ 2)⁻¹ = U ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt hUpos), Real.rpow_two]
          rw [hinv, mul_assoc]
      _ = (2 : ℝ) ^ d.toReal * U ^ (((1 : ℝ) / (d.toReal + 1)) * d.toReal + -(2 : ℝ)) := by
          rw [← Real.rpow_mul (le_of_lt hUpos), ← Real.rpow_add hUpos]
      _ ≤ (2 : ℝ) ^ d.toReal * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hU
          cases d <;> norm_num [Dim.toReal]
  have hcoeff : 1 + (2 : ℝ) ^ (d.toReal - 1) + (2 : ℝ) ^ d.toReal + 1 ≤ 14 := by
    cases d <;> norm_num [Dim.toReal]
  have hrhs_pos : 0 ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) := by positivity
  calc ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U
      ≤ U ^ (-(2 : ℝ) / (d.toReal + 1)) +
        (2 : ℝ) ^ (d.toReal - 1) * U ^ (-(2 : ℝ) / (d.toReal + 1)) +
        (2 : ℝ) ^ d.toReal * U ^ (-(2 : ℝ) / (d.toReal + 1)) +
        U ^ (-(2 : ℝ) / (d.toReal + 1)) := by linarith
    _ = (1 + (2 : ℝ) ^ (d.toReal - 1) + (2 : ℝ) ^ d.toReal + 1) *
          U ^ (-(2 : ℝ) / (d.toReal + 1)) := by ring
    _ ≤ 14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
        mul_le_mul_of_nonneg_right hcoeff hrhs_pos

/-- Proposition 5.1 core: Interval energy lower bound from `n ≥ 3 b` and `T_m ≥ T_p - (U/2 + C) b`. -/
theorem sec_5_interval_energy_bound
    (T_m T_p U C b n f : ℝ)
    (hU_nonneg : 0 ≤ U) (hb : 0 ≤ b) (hn : 3 * b ≤ n) (hU : 4 * C ≤ U)
    (hstep : T_p - (U / 2 + C) * b ≤ T_m) :
    T_p + (U / 4) * n + (U / 2) * f ≤ T_m + (U / 2) * (n + f) := by
  nlinarith

/-- Telescoping bound `∑_{r < N} (r + 2)^2 (1/2)^r ≤ 22`. -/
private lemma half_quad_partial_sum_le (N : ℕ) :
    ∑ r ∈ Finset.range N, ((r + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ r ≤ 22 := by
  let g : ℕ → ℝ := fun k => (2 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 22) * ((1 : ℝ) / 2) ^ k
  have htel : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, ((r + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ r = g 0 - g N := by
    intro n
    induction n with
    | zero => simp [g]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [g, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  rw [htel N]
  have hg0 : g 0 = 22 := by simp [g]
  have hgN : 0 ≤ g N := by positivity
  linarith

/-- Proposition 5.1 core: Convergent geometric series bound on excursion shapes
`∑_{r ≥ 2} 2 r^2 (8 d)^r (8 / U)^{r - 1} ≤ 22528 d^2 / U` for `U ≥ 128 d`. -/
theorem sec_5_excursion_series_bound (d : Dim) (U : ℝ) (hU : 128 * d.toReal ≤ U) :
    Summable (fun r : ℕ => 2 * ((r + 2 : ℕ) : ℝ) ^ 2 * (8 * d.toReal) ^ (r + 2) * (8 / U) ^ (r + 1)) ∧
    (∑' r : ℕ, 2 * ((r + 2 : ℕ) : ℝ) ^ 2 * (8 * d.toReal) ^ (r + 2) * (8 / U) ^ (r + 1)) ≤
      (22528 * d.toReal ^ 2) / U := by
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hU_pos : 0 < U := by linarith
  let f : ℕ → ℝ := fun r =>
    2 * ((r + 2 : ℕ) : ℝ) ^ 2 * (8 * d.toReal) ^ (r + 2) * (8 / U) ^ (r + 1)
  have hf_nonneg : ∀ r : ℕ, 0 ≤ f r := fun r => by positivity
  have hratio_le : 64 * d.toReal / U ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hU_pos (by norm_num)]
    linarith
  have hterm_le : ∀ r : ℕ,
      f r ≤ (1024 * d.toReal ^ 2 / U) * (((r + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ r) := by
    intro r
    have hrew : f r = (1024 * d.toReal ^ 2 / U) *
        (((r + 2 : ℕ) : ℝ) ^ 2 * (64 * d.toReal / U) ^ r) := by
      simp only [f]
      have hpow : (8 * d.toReal) ^ (r + 2) * (8 / U) ^ (r + 1) =
          (8 * d.toReal) ^ 2 * (8 / U) * (64 * d.toReal / U) ^ r := by
        rw [pow_add, pow_add, pow_one]
        have hcomb : (8 * d.toReal) ^ r * (8 / U) ^ r = (64 * d.toReal / U) ^ r := by
          rw [← mul_pow]
          congr 1
          ring
        calc (8 * d.toReal) ^ r * (8 * d.toReal) ^ 2 * ((8 / U) ^ r * (8 / U))
            = (8 * d.toReal) ^ 2 * (8 / U) * ((8 * d.toReal) ^ r * (8 / U) ^ r) := by ring
          _ = (8 * d.toReal) ^ 2 * (8 / U) * (64 * d.toReal / U) ^ r := by rw [hcomb]
      rw [mul_assoc (2 * ((r + 2 : ℕ) : ℝ) ^ 2), hpow]
      ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hratio_le r
  have hpartial : ∀ N : ℕ, ∑ r ∈ Finset.range N, f r ≤ (22528 * d.toReal ^ 2) / U := by
    intro N
    calc ∑ r ∈ Finset.range N, f r
        ≤ ∑ r ∈ Finset.range N,
            (1024 * d.toReal ^ 2 / U) * (((r + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ r) :=
          Finset.sum_le_sum (fun r _ => hterm_le r)
      _ = (1024 * d.toReal ^ 2 / U) *
            ∑ r ∈ Finset.range N, ((r + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ r := by
          rw [← Finset.mul_sum]
      _ ≤ (1024 * d.toReal ^ 2 / U) * 22 :=
          mul_le_mul_of_nonneg_left (half_quad_partial_sum_le N) (by positivity)
      _ = (22528 * d.toReal ^ 2) / U := by ring
  have hsum : Summable f := summable_of_sum_range_le hf_nonneg hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Proposition 5.1 core: Monotonicity and increment bound on `T_p - C_w p / U` imply
`T_h - C_w h / U ≤ T_p - C_w p / U + (3 U / 4) q` whenever `p + q ≥ h`. -/
theorem sec_5_winding_exponent_min
    (T : ℕ → ℝ) (U C_adj C_w : ℝ) (h p q : ℕ)
    (_hC_adj : 0 ≤ C_adj) (hC_w : 0 ≤ C_w)
    (hU_lo : 4 * C_adj + 4 * C_w ≤ U) (hU_ge1 : 1 ≤ U)
    (hstep : ∀ j : ℕ, j < max h p → |T (j + 1) - T j - U / 2| ≤ C_adj)
    (hpq : h ≤ p + q) :
    T h - C_w * (h : ℝ) / U ≤ T p - C_w * (p : ℝ) / U + (3 * U / 4) * (q : ℝ) := by
  let f : ℕ → ℝ := fun k => T k - C_w * (k : ℝ) / U
  have hU_pos : 0 < U := by linarith
  have hCw_div : C_w / U ≤ C_w := div_le_self hC_w hU_ge1
  have hCw_div_nonneg : 0 ≤ C_w / U := by positivity
  have hinc : ∀ j : ℕ, j < max h p →
      0 ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ 3 * U / 4 := by
    intro j hj
    have hst := abs_le.mp (hstep j hj)
    have hdiff : f (j + 1) - f j = (T (j + 1) - T j - U / 2) + U / 2 - C_w / U := by
      simp only [f, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    constructor <;> linarith
  change f h ≤ f p + (3 * U / 4) * (q : ℝ)
  rcases le_or_gt h p with hle | hlt
  · have hmono : ∀ d : ℕ, h + d ≤ p → f h ≤ f (h + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt_max : h + k < max h p := lt_of_lt_of_le (by omega) (le_max_right h p)
        have hstep_k := (hinc (h + k) hlt_max).1
        have hprev := ih (by omega)
        have : h + (k + 1) = (h + k) + 1 := by omega
        rw [this]
        linarith
    have hfp : f h ≤ f p := by
      have h1 := hmono (p - h) (by omega)
      have h2 : h + (p - h) = p := by omega
      rwa [h2] at h1
    have hq_nonneg : 0 ≤ (3 * U / 4) * (q : ℝ) := by positivity
    linarith
  · have hbound : ∀ d : ℕ, p + d ≤ h → f (p + d) ≤ f p + (3 * U / 4) * (d : ℝ) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt_max : p + k < max h p := lt_of_lt_of_le (by omega) (le_max_left h p)
        have hstep_k := (hinc (p + k) hlt_max).2
        have hprev := ih (by omega)
        have : p + (k + 1) = (p + k) + 1 := by omega
        rw [this]
        push_cast
        linarith
    have hfh : f h ≤ f p + (3 * U / 4) * ((h - p : ℕ) : ℝ) := by
      have h1 := hbound (h - p) (by omega)
      have h2 : p + (h - p) = h := by omega
      rwa [h2] at h1
    have hdiff_le : ((h - p : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : h - p ≤ q)
    have hmul : (3 * U / 4) * ((h - p : ℕ) : ℝ) ≤ (3 * U / 4) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    linarith

/-- Helper: `polaronR d U` is strictly positive for `U > 0`, and `(polaronR d U)^(-2) = (4/U)^(2/(d+2))`. -/
lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U := by
  unfold polaronR exchangeJ
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Helper: exact power identity `(polaronR d U)^(-2) = 4^(2/(d+2)) * U^(-2/(d+2))` for `U > 0`. -/
lemma polaronR_rpow_neg_two (d : Dim) {U : ℝ} (hU : 0 < U) :
    (polaronR d U) ^ (-(2 : ℝ)) =
      (4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) * U ^ (-(2 : ℝ) / (d.toReal + 2)) := by
  unfold polaronR exchangeJ
  rw [← Real.rpow_mul (by positivity)]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * -(2 : ℝ) = (2 : ℝ) / (d.toReal + 2) := by ring
  rw [hexp, Real.div_rpow (by norm_num) (le_of_lt hU), div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt hU)]
  congr 2
  ring

/-- Helper: `exchangeJ U * (polaronR d U)^d = (polaronR d U)^(-2)` for `U > 0`. -/
lemma exchangeJ_mul_polaronR_pow_d (d : Dim) {U : ℝ} (hU : 0 < U) :
    exchangeJ U * (polaronR d U) ^ d.toReal = (polaronR d U) ^ (-(2 : ℝ)) := by
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  unfold polaronR
  rw [← Real.rpow_mul (le_of_lt hJ_pos), ← Real.rpow_mul (le_of_lt hJ_pos)]
  conv_lhs => arg 1; rw [← Real.rpow_one (exchangeJ U)]
  rw [← Real.rpow_add hJ_pos]
  congr 1
  cases d <;> norm_num [Dim.toReal]

/-- Helper: `exchangeJ U * (polaronR d U)^(d + 2) = 1` for `U > 0`. -/
lemma exchangeJ_mul_polaronR_pow_d_add_two (d : Dim) {U : ℝ} (hU : 0 < U) :
    exchangeJ U * (polaronR d U) ^ (d.toReal + 2) = 1 := by
  have hJ_pos : 0 < exchangeJ U := by unfold exchangeJ; positivity
  unfold polaronR
  rw [← Real.rpow_mul (le_of_lt hJ_pos)]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -(1 : ℝ) := by
    cases d <;> norm_num [Dim.toReal]
  rw [hexp, Real.rpow_neg_one]
  exact mul_inv_cancel₀ (ne_of_gt hJ_pos)

/-- Helper: `(polaronR d U)^2 * (polaronR d U)^(-2) = 1` for `U > 0`. -/
lemma polaronR_sq_mul_neg_two (d : Dim) {U : ℝ} (hU : 0 < U) :
    (polaronR d U) ^ 2 * (polaronR d U) ^ (-(2 : ℝ)) = 1 := by
  have hR := polaronR_pos d hU
  rw [Real.rpow_neg (le_of_lt hR), Real.rpow_two]
  exact mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hR))

/-- Theorem 1.2 core: Error dominance `U^{-2/(d+1)} = o(R^{-2})` since `2/(d+1) > 2/(d+2)`. -/
theorem sec_5_error_dominance_over_R (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ ε * (polaronR d U) ^ (-(2 : ℝ)) := by
  let α : ℝ := 2 / ((d.toReal + 1) * (d.toReal + 2))
  have hα_pos : 0 < α := by cases d <;> norm_num [α, Dim.toReal]
  let U₀ : ℝ := max 1 ((1 / ε) ^ (1 / α))
  refine ⟨U₀, le_max_left _ _, ?_⟩
  intro U hU
  have hU_ge1 : 1 ≤ U := le_trans (le_max_left _ _) hU
  have hU_pos : 0 < U := by linarith
  have hU_ge2 : (1 / ε) ^ (1 / α) ≤ U := le_trans (le_max_right _ _) hU
  have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) := by
    apply Real.one_le_rpow (by norm_num)
    cases d <;> norm_num [Dim.toReal]
  have hpow_ge : 1 / ε ≤ U ^ α := by
    calc 1 / ε = ((1 / ε) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by positivity)]
          have : (1 / α) * α = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ U ^ α := Real.rpow_le_rpow (by positivity) hU_ge2 (le_of_lt hα_pos)
  have hneg_le : U ^ (-α) ≤ ε := by
    rw [Real.rpow_neg (le_of_lt hU_pos)]
    have hUα_pos : 0 < U ^ α := Real.rpow_pos_of_pos hU_pos α
    rw [inv_le_iff_one_le_mul₀ hUα_pos]
    have h1 := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hε)
    have h2 : ε * (1 / ε) = 1 := by field_simp
    linarith
  rw [polaronR_rpow_neg_two d hU_pos]
  have hexp_split : -(2 : ℝ) / (d.toReal + 1) = -α + -(2 : ℝ) / (d.toReal + 2) := by
    cases d <;> norm_num [α, Dim.toReal]
  rw [hexp_split, Real.rpow_add hU_pos]
  calc U ^ (-α) * U ^ (-(2 : ℝ) / (d.toReal + 2))
      ≤ ε * U ^ (-(2 : ℝ) / (d.toReal + 2)) :=
        mul_le_mul_of_nonneg_right hneg_le (by positivity)
    _ ≤ ε * ((4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) * U ^ (-(2 : ℝ) / (d.toReal + 2))) := by
        have : U ^ (-(2 : ℝ) / (d.toReal + 2)) ≤
            (4 : ℝ) ^ ((2 : ℝ) / (d.toReal + 2)) * U ^ (-(2 : ℝ) / (d.toReal + 2)) :=
          le_mul_of_one_le_left (by positivity) h4_ge1
        exact mul_le_mul_of_nonneg_left this (le_of_lt hε)

/-- Section 7.1 core: From `Δ ‖Q ψ‖^2 ≤ ‖Q H' P‖ ‖Q ψ‖ ‖P ψ‖` with spectral gap `Δ > 0`,
deduce `‖Q ψ‖ ≤ (‖Q H' P‖ / Δ) ‖P ψ‖`. -/
theorem sec_7_1_projected_eigenvalue_bound
    (gap opNorm qNorm pNorm : ℝ)
    (hgap : 0 < gap) (hop : 0 ≤ opNorm) (hq : 0 ≤ qNorm) (hp : 0 ≤ pNorm)
    (heig : gap * qNorm ^ 2 ≤ opNorm * qNorm * pNorm) :
    qNorm ≤ (opNorm / gap) * pNorm := by
  rcases eq_or_lt_of_le hq with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
    have h1 : qNorm * (qNorm * gap) ≤ qNorm * (opNorm * pNorm) := by linarith
    exact le_of_mul_le_mul_left h1 hpos

end HubbardCoexistence.Proofs
