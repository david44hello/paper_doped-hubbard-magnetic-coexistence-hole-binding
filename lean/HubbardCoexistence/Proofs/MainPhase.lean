-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.Inputs
import HubbardCoexistence.Proofs.AnalyticCores
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HubbardCoexistence.Proofs

/-- Theorem 1.1 (local coexistence, joint limit): Deduced from `LocalPhaseInputs` field extraction
and the unconditional positive-fraction algebra (`sec_8_positive_fraction_algebra`). -/
theorem theorem_1_1_local_coexistence_joint_of
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (hfrac : ∃ (c₀ c_lo C_hi : ℝ), 0 < c₀ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      ∀ (c p : ℝ), 0 < c → c < c₀ →
        M.a * p ≤ I.phase.C_seg * c →
        (∀ b : ℝ, 0 < b → c * b ^ d.toReal ≤ I.phase.C_poinc * c * b ^ (d.toReal + 2) + 2 * p) →
        c_lo * c ≤ p ∧ p ≤ C_hi * c ∧ C_hi * c < 1) :
    ∃ (c₀ c_lo C_hi : ℝ), 0 < c₀ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      ∀ (m : Model) (c : ℝ) (Lseq : ℕ → ℕ) (Useq : ℕ → ℝ) (hseq : ℕ → ℕ)
        (ψseq : ∀ n : ℕ, M.GroundState m (Lseq n) (Useq n) (hseq n))
        (ω : M.spin.SpinState),
        0 < c → c < c₀ →
        IsJointCoexistenceSeq d c Lseq Useq hseq →
        M.spin.LocalLimit (fun n => M.avgSpin m (Lseq n) (Useq n) (hseq n) (ψseq n)) ω →
        ∃ (p : ℝ) (ω_sat ω_AF : M.spin.SpinState),
          c_lo * c ≤ p ∧ p ≤ C_hi * c ∧ C_hi * c < 1 ∧
          M.spin.IsTranslationInvariant ω_sat ∧ M.spin.IsSaturated ω_sat ∧
          M.spin.IsAFMinimizer M.a ω_AF ∧
          ω = M.spin.mix p ω_sat ω_AF := by
  obtain ⟨c₁, c_lo, C_hi, hc₁, hc_lo, hC_hi, hbound⟩ := hfrac
  refine ⟨min c₁ 1, c_lo, C_hi, lt_min hc₁ zero_lt_one, hc_lo, hC_hi, ?_⟩
  intro m c Lseq Useq hseq ψseq ω hc_pos hc_lt hjoint hlim
  have hc_lt1 : c < 1 := lt_of_lt_of_le hc_lt (min_le_right _ _)
  have hc_ltc1 : c < c₁ := lt_of_lt_of_le hc_lt (min_le_left _ _)
  obtain ⟨p, ω_lo, ω_hi, hp0, hp1, hti_lo, hti_hi, hsing_lo, hsing_hi, heval, hseg, hpoinc⟩ :=
    I.phase.joint_field_extraction m c Lseq Useq hseq ψseq ω hc_pos hc_lt1 hjoint hlim
  obtain ⟨hp_lo, hp_hi, hChic_lt1⟩ := hbound c p hc_pos hc_ltc1 hseg hpoinc
  have hsat : M.spin.IsSaturated ω_lo :=
    M.spin.zero_singlet_implies_saturated ω_lo hti_lo hsing_lo
  have haf : M.spin.IsAFMinimizer M.a ω_hi := ⟨hti_hi, hsing_hi⟩
  have hmix : ω = M.spin.mix p ω_lo ω_hi := by
    apply M.spin.eval_ext
    intro w
    rw [heval w, M.spin.eval_mix p hp0 hp1 ω_lo ω_hi w]
  exact ⟨p, ω_lo, ω_hi, hp_lo, hp_hi, hChic_lt1, hti_lo, hsat, haf, hmix⟩

/-- Helper: given a sequence `seq` converging pointwise to `ω` on every finite window `w : ℕ`,
for any `k : ℕ` and `ε > 0` there is a uniform index `N₀` after which `|eval (seq n) w - eval ω w| < ε`
for all `w ≤ k`. -/
private lemma localLimit_finset_uniform
    {d : Dim} (S : SpinStateTheory d) (seq : ℕ → S.SpinState) (ω : S.SpinState)
    (hlim : S.LocalLimit seq ω) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ w : ℕ, w ≤ k → |S.eval (seq n) w - S.eval ω w| < ε := by
  induction k with
  | zero =>
    obtain ⟨N₀, hN₀⟩ := hlim 0 ε hε
    refine ⟨N₀, ?_⟩
    intro n hn w hw
    have hw0 : w = 0 := Nat.eq_zero_of_le_zero hw
    rw [hw0]
    exact hN₀ n hn
  | succ k ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := hlim (k + 1) ε hε
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn w hw
    rcases Nat.eq_or_lt_of_le hw with rfl | hlt
    · exact hN₂ n (le_trans (le_max_right _ _) hn)
    · exact hN₁ n (le_trans (le_max_left _ _) hn) w (Nat.lt_succ_iff.mp hlt)

/-- Theorem 1.1 (local coexistence, iterated limit): Deduced from the joint-limit theorem by
explicit diagonal selection over the countable basis of finite local spin windows (Section 8). -/
theorem theorem_1_1_local_coexistence_iterated_of
    {d : Dim} (M : HubbardTheory d) (_I : PaperInputs M)
    (hjoint_thm :
      ∃ (c₀ c_lo C_hi : ℝ), 0 < c₀ ∧ 0 < c_lo ∧ 0 < C_hi ∧
        ∀ (m : Model) (c : ℝ) (Lseq : ℕ → ℕ) (Useq : ℕ → ℝ) (hseq : ℕ → ℕ)
          (ψseq : ∀ n : ℕ, M.GroundState m (Lseq n) (Useq n) (hseq n))
          (ω : M.spin.SpinState),
          0 < c → c < c₀ →
          IsJointCoexistenceSeq d c Lseq Useq hseq →
          M.spin.LocalLimit (fun n => M.avgSpin m (Lseq n) (Useq n) (hseq n) (ψseq n)) ω →
          ∃ (p : ℝ) (ω_sat ω_AF : M.spin.SpinState),
            c_lo * c ≤ p ∧ p ≤ C_hi * c ∧ C_hi * c < 1 ∧
            M.spin.IsTranslationInvariant ω_sat ∧ M.spin.IsSaturated ω_sat ∧
            M.spin.IsAFMinimizer M.a ω_AF ∧
            ω = M.spin.mix p ω_sat ω_AF) :
    ∃ (c₀ c_lo C_hi : ℝ), 0 < c₀ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      ∀ (m : Model) (c : ℝ) (δseq : ℕ → ℝ) (Useq : ℕ → ℝ) (ωseq : ℕ → M.spin.SpinState)
        (ω : M.spin.SpinState),
        0 < c → c < c₀ →
        (∀ k : ℕ, 0 < Useq k ∧ M.IsThermoLocalLimit m (δseq k) (Useq k) (ωseq k)) →
        (∀ B : ℝ, ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → B ≤ polaronR d (Useq k)) →
        (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          |δseq k * (polaronR d (Useq k)) ^ d.toReal - c| < ε) →
        M.spin.LocalLimit ωseq ω →
        ∃ (p : ℝ) (ω_sat ω_AF : M.spin.SpinState),
          c_lo * c ≤ p ∧ p ≤ C_hi * c ∧ C_hi * c < 1 ∧
          M.spin.IsTranslationInvariant ω_sat ∧ M.spin.IsSaturated ω_sat ∧
          M.spin.IsAFMinimizer M.a ω_AF ∧
          ω = M.spin.mix p ω_sat ω_AF := by
  obtain ⟨c₀, c_lo, C_hi, hc₀, hc_lo, hC_hi, hjoint⟩ := hjoint_thm
  refine ⟨c₀, c_lo, C_hi, hc₀, hc_lo, hC_hi, ?_⟩
  intro m c δseq Useq ωseq ω hc_pos hc_lt hthermo hR_inf hδR hω_lim
  -- Diagonal selection: for each k, pick a finite-volume torus (L_k, h_k, ψ_k) from the
  -- thermodynamic limit at (δ_k, U_k) with L_k ≥ k * R_k, |δ'_k - δ_k| * R_k^d < 1/(k+1),
  -- and |eval(ψ_k, w) - eval(ω_k, w)| < 1/(k+1) for all w ≤ k.
  have hdiag : ∀ k : ℕ, ∃ (L_k h_k : ℕ) (ψ_k : M.GroundState m L_k (Useq k) h_k),
      IsEvenTorusSize L_k ∧ 1 ≤ h_k ∧ h_k ≤ torusSites d L_k ∧
      (k : ℝ) * polaronR d (Useq k) ≤ (L_k : ℝ) ∧
      |holeDensity d L_k h_k - δseq k| * (polaronR d (Useq k)) ^ d.toReal < 1 / ((k : ℝ) + 1) ∧
      (∀ w : ℕ, w ≤ k →
        |M.spin.eval (M.avgSpin m L_k (Useq k) h_k ψ_k) w - M.spin.eval (ωseq k) w| <
          1 / ((k : ℝ) + 1)) := by
    intro k
    have hUk : 0 < Useq k := (hthermo k).1
    have hRk_pos : 0 < polaronR d (Useq k) := polaronR_pos d hUk
    have hRkd_pos : 0 < (polaronR d (Useq k)) ^ d.toReal := Real.rpow_pos_of_pos hRk_pos _
    obtain ⟨Lseq, hseq, ψseq, hvalid, hLinf, hδlim, hspinlim⟩ := (hthermo k).2
    let B_L : ℕ := Nat.ceil ((k : ℝ) * polaronR d (Useq k))
    obtain ⟨N₁, hN₁⟩ := hLinf B_L
    have hε_δ : 0 < 1 / (((k : ℝ) + 1) * (polaronR d (Useq k)) ^ d.toReal) := by positivity
    obtain ⟨N₂, hN₂⟩ := hδlim _ hε_δ
    have hε_w : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N₃, hN₃⟩ := localLimit_finset_uniform M.spin _ (ωseq k) hspinlim k _ hε_w
    let n := max (max N₁ N₂) N₃
    refine ⟨Lseq n, hseq n, ψseq n, (hvalid n).1, (hvalid n).2.1, (hvalid n).2.2, ?_, ?_, ?_⟩
    · have h1 : B_L ≤ Lseq n := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
      have h2 : (k : ℝ) * polaronR d (Useq k) ≤ (B_L : ℝ) := Nat.le_ceil _
      exact le_trans h2 (by exact_mod_cast h1)
    · have h1 := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
      have hmul := mul_lt_mul_of_pos_right h1 hRkd_pos
      have hsimp : 1 / (((k : ℝ) + 1) * (polaronR d (Useq k)) ^ d.toReal) *
          (polaronR d (Useq k)) ^ d.toReal = 1 / ((k : ℝ) + 1) := by
        have hne : (polaronR d (Useq k)) ^ d.toReal ≠ 0 := ne_of_gt hRkd_pos
        field_simp
      linarith
    · exact hN₃ n (le_max_right _ _)
  choose Ldiag hdiag_h ψdiag hL_even hh_ge1 hh_leN hL_big hδ_close hspin_close using hdiag
  apply hjoint m c Ldiag Useq hdiag_h ψdiag ω hc_pos hc_lt
  · -- Verify IsJointCoexistenceSeq d c Ldiag Useq hdiag_h
    refine ⟨?_, hR_inf, ?_, ?_⟩
    · intro k
      exact ⟨hL_even k, (hthermo k).1, hh_ge1 k, hh_leN k⟩
    · intro B
      refine ⟨Nat.ceil (max B 0), ?_⟩
      intro k hk
      have hRk_pos : 0 < polaronR d (Useq k) := polaronR_pos d (hthermo k).1
      have hBk : B ≤ (k : ℝ) := le_trans (le_max_left B 0)
        (le_trans (Nat.le_ceil _) (by exact_mod_cast hk))
      exact le_trans (mul_le_mul_of_nonneg_right hBk (le_of_lt hRk_pos)) (hL_big k)
    · intro ε hε
      obtain ⟨K₁, hK₁⟩ := hδR (ε / 2) (by linarith)
      let K₂ := Nat.ceil (2 / ε)
      refine ⟨max K₁ K₂, ?_⟩
      intro k hk
      have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
      have h2 := hδ_close k
      have hk_ge : 2 / ε ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hk)
      have hinv_lt : 1 / ((k : ℝ) + 1) < ε / 2 := by
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hk1_pos]
        have hlt : 2 / ε < (k : ℝ) + 1 := by linarith
        have hmul := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < ε / 2)
        have hsimp : (ε / 2) * (2 / ε) = 1 := by field_simp
        linarith
      have hRk_pos : 0 < polaronR d (Useq k) := polaronR_pos d (hthermo k).1
      have hRkd_pos : 0 < (polaronR d (Useq k)) ^ d.toReal := Real.rpow_pos_of_pos hRk_pos _
      have hsplit : holeDensity d (Ldiag k) (hdiag_h k) * (polaronR d (Useq k)) ^ d.toReal - c =
          (holeDensity d (Ldiag k) (hdiag_h k) - δseq k) * (polaronR d (Useq k)) ^ d.toReal +
          (δseq k * (polaronR d (Useq k)) ^ d.toReal - c) := by ring
      rw [hsplit]
      have htri := abs_add_le
        ((holeDensity d (Ldiag k) (hdiag_h k) - δseq k) * (polaronR d (Useq k)) ^ d.toReal)
        (δseq k * (polaronR d (Useq k)) ^ d.toReal - c)
      rw [abs_mul, abs_of_pos hRkd_pos] at htri
      linarith
  · -- Verify LocalLimit of diagonal averaged spin states to ω
    intro w ε hε
    obtain ⟨K₁, hK₁⟩ := hω_lim w (ε / 2) (by linarith)
    let K₂ := Nat.ceil (2 / ε)
    refine ⟨max (max K₁ K₂) w, ?_⟩
    intro k hk
    have h1 := hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
    have h2 := hspin_close k w (le_trans (le_max_right _ _) hk)
    have hk_ge : 2 / ε ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
    have hinv_lt : 1 / ((k : ℝ) + 1) < ε / 2 := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hk1_pos]
      have hlt : 2 / ε < (k : ℝ) + 1 := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < ε / 2)
      have hsimp : (ε / 2) * (2 / ε) = 1 := by field_simp
      linarith
    have hsplit :
        M.spin.eval (M.avgSpin m (Ldiag k) (Useq k) (hdiag_h k) (ψdiag k)) w - M.spin.eval ω w =
        (M.spin.eval (M.avgSpin m (Ldiag k) (Useq k) (hdiag_h k) (ψdiag k)) w - M.spin.eval (ωseq k) w) +
        (M.spin.eval (ωseq k) w - M.spin.eval ω w) := by ring
    rw [hsplit]
    have htri := abs_add_le
      (M.spin.eval (M.avgSpin m (Ldiag k) (Useq k) (hdiag_h k) (ψdiag k)) w - M.spin.eval (ωseq k) w)
      (M.spin.eval (ωseq k) w - M.spin.eval ω w)
    linarith

end HubbardCoexistence.Proofs
