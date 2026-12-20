-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.SpinCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace HubbardCoexistence.Proofs

open scoped BigOperators

private lemma sum_three_spin {M : Type*} [AddCommMonoid M] (f : Fin 2 × Fin 2 × Fin 2 → M) :
    (∑ s : Fin 2 × Fin 2 × Fin 2, f s) =
      f (0, 0, 0) + f (0, 0, 1) + f (0, 1, 0) + f (0, 1, 1) +
      f (1, 0, 0) + f (1, 0, 1) + f (1, 1, 0) + f (1, 1, 1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  abel

private lemma orbit_transposition_normSq (x y z : ℂ) :
    2 * (Complex.normSq x + Complex.normSq y + Complex.normSq z) ≤
      2 * Complex.normSq (x + y) + 2 * Complex.normSq (x + z) +
      4 * Complex.normSq y + 4 * Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (x.re + y.re + z.re), sq_nonneg (x.im + y.im + z.im),
             sq_nonneg (y.re - z.re), sq_nonneg (y.im - z.im)]

private lemma orbit_cycle_singlet_normSq (x y z : ℂ) :
    3 * Complex.normSq (x - y) ≤
      2 * (Complex.normSq (x - y) + Complex.normSq (y - z) + Complex.normSq (z - x)) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (x.re + y.re - 2 * z.re), sq_nonneg (x.im + y.im - 2 * z.im)]

private lemma normSq_add_self (w : ℂ) : Complex.normSq (w + w) = 4 * Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

private lemma normSq_half_mul (w : ℂ) :
    Complex.normSq (((1 : ℂ) / 2) * w) = (1 / 4 : ℝ) * Complex.normSq w := by
  rw [Complex.normSq_mul]
  have h : Complex.normSq ((1 : ℂ) / 2) = (1 / 4 : ℝ) := by
    simp
    norm_num
  rw [h]

private lemma normSq_sub_comm (u w : ℂ) : Complex.normSq (u - w) = Complex.normSq (w - u) := by
  have : u - w = -(w - u) := by ring
  rw [this, Complex.normSq_neg]

/-- Lemma 2.1 core: The alternating subspace on `(ℂ^2)^{⊗ 3}` is identically zero. -/
theorem lem_2_1_alt_proj_zero (v : ThreeSpin) :
    altProj3 v = 0 := by
  funext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [altProj3, cycle3, swap12, swap13, swap23] <;> ring

/-- Lemma 2.1 core: For any three-spin-`1/2` vector `v ∈ (ℂ^2)^{⊗ 3}`,
`‖(I + T_{12}) v‖^2 + ‖(I + T_{13}) v‖^2 ≥ 2 ‖v‖^2`. -/
theorem lem_2_1_three_spin_transposition_bound (v : ThreeSpin) :
    2 * sqNorm3 v ≤ sqNorm3 (v + swap12 v) + sqNorm3 (v + swap13 v) := by
  simp only [sqNorm3, sum_three_spin, Pi.add_apply, swap12, swap13, normSq_add_self]
  have hcomm : ∀ u w : ℂ, Complex.normSq (u + w) = Complex.normSq (w + u) :=
    fun u w => by rw [add_comm]
  rw [hcomm (v (0, 1, 0)) (v (1, 0, 0)),
      hcomm (v (0, 0, 1)) (v (1, 0, 0)),
      hcomm (v (1, 0, 1)) (v (0, 1, 1)),
      hcomm (v (1, 1, 0)) (v (0, 1, 1))]
  have horb1 := orbit_transposition_normSq (v (1, 0, 0)) (v (0, 1, 0)) (v (0, 0, 1))
  have horb2 := orbit_transposition_normSq (v (0, 1, 1)) (v (1, 0, 1)) (v (1, 1, 0))
  have h000 : 0 ≤ Complex.normSq (v (0, 0, 0)) := Complex.normSq_nonneg _
  have h111 : 0 ≤ Complex.normSq (v (1, 1, 1)) := Complex.normSq_nonneg _
  linarith

/-- Lemma 2.1 core: Summing pair bounds `‖f‖^2 ≤ C s^2 (D_i + D_j)` over all unordered label pairs
`i < j` among `m ≥ 2` holes yields `m / (2 C s^2) * ‖f‖^2 ≤ ∑_i D_i`. -/
theorem lem_2_1_pair_summation_bound
    {m : ℕ} (hm : 2 ≤ m) (C s normSq : ℝ) (D : Fin m → ℝ)
    (hC : 0 < C) (hs : 0 < s)
    (hpair : ∀ i j : Fin m, i ≠ j → normSq ≤ C * s ^ 2 * (D i + D j)) :
    (m : ℝ) / (2 * C * s ^ 2) * normSq ≤ ∑ i : Fin m, D i := by
  have hsum :
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, normSq ≤
      ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (C * s ^ 2 * (D i + D j)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    exact hpair i j (Finset.ne_of_mem_erase hj).symm
  have hcard_erase : ∀ i : Fin m, ((Finset.univ : Finset (Fin m)).erase i).card = m - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hlhs :
      (∑ i : Fin m, ∑ _j ∈ (Finset.univ : Finset (Fin m)).erase i, normSq) =
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * normSq := by
    simp only [Finset.sum_const, hcard_erase, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  have hrhs_inner : ∀ i : Fin m,
      (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (D i + D j)) =
        ((m - 1 : ℕ) : ℝ) * D i + ((∑ j : Fin m, D j) - D i) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard_erase, nsmul_eq_mul,
        Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have hrhs :
      (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (C * s ^ 2 * (D i + D j))) =
        2 * C * s ^ 2 * ((m - 1 : ℕ) : ℝ) * (∑ i : Fin m, D i) := by
    have hfactor :
        (∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (C * s ^ 2 * (D i + D j))) =
        C * s ^ 2 * ∑ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (D i + D j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hfactor]
    simp only [hrhs_inner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
               Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : 1 ≤ m := by omega
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hm_cast]
    ring
  rw [hlhs, hrhs] at hsum
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * C * s ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  nlinarith

/-- Lemma 3.1 & Section 7.3 core: On `(ℂ^2)^{⊗ 3}`, the singlet projection `P_{12}` and the
3-cycle `V` satisfy `‖P_{12} v‖^2 ≤ (1 / 3) ‖(I - V) v‖^2`. -/
theorem lem_3_1_three_cycle_singlet_bound (v : ThreeSpin) :
    3 * sqNorm3 (singletProj12 v) ≤ sqNorm3 (v - cycle3 v) := by
  simp only [sqNorm3, sum_three_spin, Pi.sub_apply, singletProj12, swap12, cycle3,
             sub_self, mul_zero, Complex.normSq_zero, normSq_half_mul]
  rw [normSq_sub_comm (v (0, 1, 0)) (v (1, 0, 0)),
      normSq_sub_comm (v (1, 0, 1)) (v (0, 1, 1)),
      normSq_sub_comm (v (0, 0, 1)) (v (0, 1, 0)),
      normSq_sub_comm (v (1, 0, 0)) (v (0, 0, 1)),
      normSq_sub_comm (v (0, 1, 1)) (v (1, 1, 0)),
      normSq_sub_comm (v (1, 1, 0)) (v (1, 0, 1))]
  have horb1 := orbit_cycle_singlet_normSq (v (1, 0, 0)) (v (0, 1, 0)) (v (0, 0, 1))
  have horb2 := orbit_cycle_singlet_normSq (v (0, 1, 1)) (v (1, 0, 1)) (v (1, 1, 0))
  linarith

/-- Section 7.3 core: Angular transport identity and nonnegativity on any two complex-weighted
amplitude pairs: `‖f - g‖^2 - (‖f‖ - ‖g‖)^2 = 2 (‖f‖ ‖g‖ - Re⟨f, g⟩) ≥ 0`. -/
theorem sec_7_3_angular_transport_identity
    (norm_f norm_g re_inner : ℝ) (hf : 0 ≤ norm_f) (hg : 0 ≤ norm_g)
    (hcs : re_inner ≤ norm_f * norm_g) :
    (norm_f ^ 2 + norm_g ^ 2 - 2 * re_inner) - (norm_f - norm_g) ^ 2 =
      2 * (norm_f * norm_g - re_inner) ∧
    0 ≤ 2 * (norm_f * norm_g - re_inner) := by
  have _ := hf
  have _ := hg
  exact ⟨by ring, by linarith⟩

end HubbardCoexistence.Proofs
