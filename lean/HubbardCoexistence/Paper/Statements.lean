-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.SpinCore
public import HubbardCoexistence.Defs.Inputs
import HubbardCoexistence.Proofs.SpinAlgebra
import HubbardCoexistence.Proofs.BesselBinding
import HubbardCoexistence.Proofs.PhaseCore
import HubbardCoexistence.Proofs.AnalyticCores
import HubbardCoexistence.Proofs.MainTransfer
import HubbardCoexistence.Proofs.MainDropletPin
import HubbardCoexistence.Proofs.MainPhase
import HubbardCoexistence.Proofs.ModelWitness

@[expose] public section

namespace HubbardCoexistence

open scoped BigOperators

/-! ### Part I: Main Theorems and Corollaries (Section 1) -/

/-- Theorem 1.1 (local coexistence, joint limit): Along any joint limit `R → ∞`, `L / R → ∞`,
`δ R^d → c` with `0 < c < c_0(d)`, for either Hamiltonian (`hubbard` or `tJ`), every
translation-averaged local spin limit of ground states is a mixture `p ω_sat + (1 - p) ω_AF`
of translation-invariant saturated and antiferromagnetic energy-minimizing spin states with
`c_d c ≤ p ≤ C_d c < 1`. -/
theorem theorem_1_1_local_coexistence_joint
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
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
          ω = M.spin.mix p ω_sat ω_AF :=
  Proofs.theorem_1_1_local_coexistence_joint_of M I
    (Proofs.sec_8_positive_fraction_algebra d M.a I.phase.C_seg I.phase.C_poinc
      M.ha_pos I.phase.hC_seg_pos I.phase.hC_poinc_pos)

/-- Theorem 1.1 (local coexistence, iterated limit): Taking the thermodynamic limit first at fixed
density and coupling, and then letting `R → ∞` with `δ R^d → c` (`0 < c < c_0(d)`), for either
Hamiltonian every translation-averaged local spin limit of ground states is a mixture
`p ω_sat + (1 - p) ω_AF` of translation-invariant saturated and antiferromagnetic energy-minimizing
spin states with `c_d c ≤ p ≤ C_d c < 1`. -/
theorem theorem_1_1_local_coexistence_iterated
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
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
          ω = M.spin.mix p ω_sat ω_AF :=
  Proofs.theorem_1_1_local_coexistence_iterated_of M I (theorem_1_1_local_coexistence_joint M I)

/-- Theorem 1.2 (uniform comparison): For sufficiently large `U`, every even `L ≥ 4`, and every
`1 ≤ h ≤ N`, `|X_h - Y_h| ≤ C_d h U^{-2 / (d + 1)}`. -/
theorem theorem_1_2_uniform_comparison
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
    ∃ (U₀ C_d : ℝ), 0 < U₀ ∧ 0 < C_d ∧
      ∀ (L : ℕ) (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        |M.X L U h - M.Y L U h| ≤ C_d * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
  Proofs.theorem_1_2_uniform_comparison M I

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
          C_d * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) :=
  Proofs.theorem_1_2_crossover_bounds M I

/-- Theorem 1.3 (one-hole asymptotic): As `R → ∞` with `L / R → ∞`,
both `R^2 X_1 → C_1` and `R^2 Y_1 → C_1`. -/
theorem theorem_1_3_one_hole_asymptotic
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
    JointLimitTo d (fun L U => (polaronR d U) ^ 2 * M.X L U 1) M.C1 ∧
    JointLimitTo d (fun L U => (polaronR d U) ^ 2 * M.Y L U 1) M.C1 :=
  Proofs.theorem_1_3_one_hole_asymptotic_of M I
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).1

/-- Theorem 1.3 (two-hole binding, unpinned): Eventually as `R → ∞` with `L / R → ∞`,
`c_d R^{-2} ≤ 2 E_1 - E_2 - E_0 ≤ C_d R^{-2}` and
`c_d R^{-2} ≤ 2 F_1 - F_2 - F_0 ≤ C_d R^{-2}` without any pinning potential. -/
theorem theorem_1_3_two_hole_binding
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
    ∃ (c_d C_d R₀ M₀ : ℝ), 0 < c_d ∧ 0 < C_d ∧ 0 < R₀ ∧ 0 < M₀ ∧
      ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U →
        R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
        c_d * (polaronR d U) ^ (-(2 : ℝ)) ≤ 2 * M.E L U 1 - M.E L U 2 - M.E L U 0 ∧
        2 * M.E L U 1 - M.E L U 2 - M.E L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ)) ∧
        c_d * (polaronR d U) ^ (-(2 : ℝ)) ≤ 2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ∧
        2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ)) :=
  Proofs.theorem_1_3_two_hole_binding_of M I
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).1
    (Proofs.sec_6_2_ball_energy_unique_min d (M.lam1 + M.lam2) M.a M.omega_d
      (add_pos M.hlam1_pos M.hlam2_pos) M.ha_pos M.homega_pos).1
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).2.1
    (Proofs.sec_6_3_binding_gap_from_bessel_of M I.ball
      (Proofs.sec_6_3_binding_criterion_iff d M.lam1 M.lam2 M.a M.omega_d
        M.hlam1_pos M.hlam2_pos M.ha_pos M.homega_pos)
      Proofs.sec_6_3_bessel_2d_binding_strict
      Proofs.sec_6_3_spherical_bessel_3d_binding_strict)

/-- Theorem 1.3 (charge gap corollary): By particle-hole symmetry on even bipartite tori,
the Hubbard charge gap satisfies `E_1 + E_{-1} - 2 E_0 = U - 4 d + 2 C_1 R^{-2} + o(R^{-2})`
as `R → ∞` with `L / R → ∞`. -/
theorem theorem_1_3_charge_gap_corollary
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
    JointLimitTo d
      (fun L U =>
        (polaronR d U) ^ 2 * ((M.E L U 1 + M.E_plus1 L U - 2 * M.E L U 0) - (U - 4 * d.toReal)))
      (2 * M.C1) :=
  Proofs.theorem_1_3_charge_gap_corollary_of M I
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).1

/-- Theorem 1.3 (thermodynamic-first limits and finite-U binding): Because the joint limits are
uniform, the one-hole asymptotics also apply with the thermodynamic limit `L → ∞` taken first
(at each sufficiently large finite `U`, both upper and lower thermodynamic limits of `R^2 X_1`
and `R^2 Y_1` lie within `ε` of `C_1`), and the two-hole binding inequalities hold for every
sufficiently large finite `U` on all sufficiently large even tori `L ≥ L_0(U)`. -/
theorem theorem_1_3_thermo_first_energy_limits
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M) :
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
          2 * M.F L U 1 - M.F L U 2 - M.F L U 0 ≤ C_d * (polaronR d U) ^ (-(2 : ℝ))) :=
  Proofs.theorem_1_3_thermo_first_energy_limits_of M I
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).1
    (Proofs.sec_6_2_ball_energy_unique_min d (M.lam1 + M.lam2) M.a M.omega_d
      (add_pos M.hlam1_pos M.hlam2_pos) M.ha_pos M.homega_pos).1
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).2.1
    (Proofs.sec_6_3_binding_gap_from_bessel_of M I.ball
      (Proofs.sec_6_3_binding_criterion_iff d M.lam1 M.lam2 M.a M.omega_d
        M.hlam1_pos M.hlam2_pos M.ha_pos M.homega_pos)
      Proofs.sec_6_3_bessel_2d_binding_strict
      Proofs.sec_6_3_spherical_bessel_3d_binding_strict)

/-- Theorem 1.3 (pinned vacancy density): With weak pin `-λ R^{-2} ∑_{i ∈ D} (1 - n_i)` (`λ > 0`),
for every ground state of either pinned model, both the rescaled vacancy probability and the
rescaled expected net deficit converge in `L^1_loc` to `φ^2` as `R → ∞` with `L / R → ∞`. -/
theorem theorem_1_3_pinned_vacancy_density
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (m : Model) (lam : ℝ) (hlam : 0 < lam) :
    ∀ (M_box ε : ℝ), 0 < M_box → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |M.pinnedVacancyL1Err m L U lam ψ M_box| < ε ∧
          |M.pinnedDeficitL1Err m L U lam ψ M_box| < ε :=
  Proofs.theorem_1_3_pinned_vacancy_density M I m lam hlam

/-- Theorem 1.3 (pinned total spin): Under the same weak pin `-λ R^{-2} ∑_{i ∈ D} (1 - n_i)`
(`λ > 0`), for every ground state of either pinned model,
`|D|^{-2} ⟨(∑_{i ∈ D} S_i)^2⟩ → 1 / 4` as `R → ∞` with `L / R → ∞`. -/
theorem theorem_1_3_pinned_total_spin
    {d : Dim} (M : HubbardTheory d) (I : PaperInputs M)
    (m : Model) (lam : ℝ) (hlam : 0 < lam) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |M.pinnedTotalSpinSq m L U lam ψ - (1 / 4 : ℝ)| < ε :=
  Proofs.theorem_1_3_pinned_total_spin M I m lam hlam

/-! ### Part II: Supporting Paper Propositions and Deductions (Sections 3–6) -/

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
          C_d * (h : ℝ) * max ((polaronR d U) ^ (-(2 : ℝ))) ((holeDensity d L h) ^ ((2 : ℝ) / d.toReal)) :=
  Proofs.prop_3_2_crossover M K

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
          shiftB (M.F L U h) (M.F L U 0) U h + C_d * (h : ℝ) * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
  Proofs.prop_4_3_sparse M R

/-- Proposition 5.1: Charge-sector lower bound `E_h ≥ T_h - C_d h / U` uniformly in `L` and `h`. -/
theorem prop_5_1_winding
    {d : Dim} (M : HubbardTheory d) (R : LocalRotationInputs M) (W : WindingExpansionInputs M) :
    ∃ (U₀ C_d : ℝ), 1 ≤ U₀ ∧ 0 < C_d ∧
      ∀ (L : ℕ) (U : ℝ) (h : ℕ),
        IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
        M.T L U h - C_d * (h : ℝ) / U ≤ M.E L U h :=
  Proofs.prop_5_1_winding M R W

/-- Section 6.3: Strict continuum two-hole binding gap `C_2 < 2 C_1`, deduced from the
unconditional Bessel (`d = 2`) and spherical Bessel (`d = 3`) eigenvalue bounds. -/
theorem sec_6_3_binding_gap_from_bessel
    {d : Dim} (M : HubbardTheory d) (B : ContinuumBallInputs M) :
    M.C2 < 2 * M.C1 :=
  Proofs.sec_6_3_binding_gap_from_bessel_of M B
    (Proofs.sec_6_3_binding_criterion_iff d M.lam1 M.lam2 M.a M.omega_d
      M.hlam1_pos M.hlam2_pos M.ha_pos M.homega_pos)
    Proofs.sec_6_3_bessel_2d_binding_strict
    Proofs.sec_6_3_spherical_bessel_3d_binding_strict

/-- Section 6.3: Projected `t-J` one-hole energy asymptotic `R^2 Y_1 → C_1`. -/
theorem sec_6_3_one_hole_tJ_asymptotic
    {d : Dim} (M : HubbardTheory d) (B : ContinuumBallInputs M) :
    JointLimitTo d (fun L U => (polaronR d U) ^ 2 * M.Y L U 1) M.C1 :=
  Proofs.sec_6_3_one_hole_tJ_asymptotic_of M B
    (Proofs.sec_6_2_ball_energy_unique_min d M.lam1 M.a M.omega_d M.hlam1_pos M.ha_pos M.homega_pos).1

/-! ### Part III: Unconditional Concrete Mathematical Cores (Sections 2–8) -/

/-- Lemma 2.1 core: The alternating subspace on `(ℂ^2)^{⊗ 3}` is identically zero. -/
theorem lem_2_1_alt_proj_zero (v : ThreeSpin) :
    altProj3 v = 0 :=
  Proofs.lem_2_1_alt_proj_zero v

/-- Lemma 2.1 core: For any three-spin-`1/2` vector `v ∈ (ℂ^2)^{⊗ 3}`,
`‖(I + T_{12}) v‖^2 + ‖(I + T_{13}) v‖^2 ≥ 2 ‖v‖^2`. -/
theorem lem_2_1_three_spin_transposition_bound (v : ThreeSpin) :
    2 * sqNorm3 v ≤ sqNorm3 (v + swap12 v) + sqNorm3 (v + swap13 v) :=
  Proofs.lem_2_1_three_spin_transposition_bound v

/-- Lemma 2.1 core: Summing pair bounds `‖f‖^2 ≤ C s^2 (D_i + D_j)` over all unordered label pairs
`i < j` among `m ≥ 2` holes yields `m / (2 C s^2) * ‖f‖^2 ≤ ∑_i D_i`. -/
theorem lem_2_1_pair_summation_bound
    {m : ℕ} (hm : 2 ≤ m) (C s normSq : ℝ) (D : Fin m → ℝ)
    (hC : 0 < C) (hs : 0 < s)
    (hpair : ∀ i j : Fin m, i ≠ j → normSq ≤ C * s ^ 2 * (D i + D j)) :
    (m : ℝ) / (2 * C * s ^ 2) * normSq ≤ ∑ i : Fin m, D i :=
  Proofs.lem_2_1_pair_summation_bound hm C s normSq D hC hs hpair

/-- Lemma 3.1 & Section 7.3 core: On `(ℂ^2)^{⊗ 3}`, the singlet projection `P_{12}` and the
3-cycle `V` satisfy `‖P_{12} v‖^2 ≤ (1 / 3) ‖(I - V) v‖^2`. -/
theorem lem_3_1_three_cycle_singlet_bound (v : ThreeSpin) :
    3 * sqNorm3 (singletProj12 v) ≤ sqNorm3 (v - cycle3 v) :=
  Proofs.lem_3_1_three_cycle_singlet_bound v

/-- Lemma 4.1 core: Cauchy-Schwarz absorption `C U^{-1} √(n M) ≤ (U / 8) M + 2 C^2 n / U^3`. -/
theorem sec_4_1_commutator_cs_absorb
    (C U n M : ℝ) (hU : 0 < U) (hn : 0 ≤ n) (hM : 0 ≤ M) :
    C * U⁻¹ * Real.sqrt (n * M) ≤ (U / 8) * M + 2 * C ^ 2 * n / U ^ 3 :=
  Proofs.sec_4_1_commutator_cs_absorb C U n M hU hn hM

/-- Section 4.2 core: Single-site defect reset inequality `U p / 2 ≤ 2 K √p` implies
`p ≤ 16 K^2 / U^2` and `2 K √p ≤ 8 K^2 / U`. -/
theorem sec_4_2_reset_defect_bound
    (U K p : ℝ) (hU : 0 < U) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hreset : U * p / 2 ≤ 2 * K * Real.sqrt p) :
    p ≤ 16 * K ^ 2 / U ^ 2 ∧ 2 * K * Real.sqrt p ≤ 8 * K ^ 2 / U :=
  Proofs.sec_4_2_reset_defect_bound U K p hU hK hp hreset

/-- Proposition 4.3 core: Choosing `ℓ = ⌈U^{1/(d+1)}⌉` bounds the localization-rotation error
`ℓ^{-2} + ℓ^{d-1}/U + ℓ^d/U^2 + 1/U` by `14 U^{-2/(d+1)}` for all `U ≥ 1`. -/
theorem sec_4_3_sparse_scale_opt (d : Dim) (U : ℝ) (hU : 1 ≤ U) :
    let ell : ℝ := ((Nat.ceil (U ^ ((1 : ℝ) / (d.toReal + 1))) : ℕ) : ℝ)
    1 ≤ ell ∧
    ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U ≤
      14 * U ^ (-(2 : ℝ) / (d.toReal + 1)) :=
  Proofs.sec_4_3_sparse_scale_opt d U hU

/-- Proposition 5.1 core: Interval energy lower bound from `n ≥ 3 b` and `T_m ≥ T_p - (U/2 + C) b`. -/
theorem sec_5_interval_energy_bound
    (T_m T_p U C b n f : ℝ)
    (hU_nonneg : 0 ≤ U) (hb : 0 ≤ b) (hn : 3 * b ≤ n) (hU : 4 * C ≤ U)
    (hstep : T_p - (U / 2 + C) * b ≤ T_m) :
    T_p + (U / 4) * n + (U / 2) * f ≤ T_m + (U / 2) * (n + f) :=
  Proofs.sec_5_interval_energy_bound T_m T_p U C b n f hU_nonneg hb hn hU hstep

/-- Proposition 5.1 core: Convergent geometric series bound on excursion shapes
`∑_{r ≥ 2} 2 r^2 (8 d)^r (8 / U)^{r - 1} ≤ 22528 d^2 / U` for `U ≥ 128 d`. -/
theorem sec_5_excursion_series_bound (d : Dim) (U : ℝ) (hU : 128 * d.toReal ≤ U) :
    Summable (fun r : ℕ => 2 * ((r + 2 : ℕ) : ℝ) ^ 2 * (8 * d.toReal) ^ (r + 2) * (8 / U) ^ (r + 1)) ∧
    (∑' r : ℕ, 2 * ((r + 2 : ℕ) : ℝ) ^ 2 * (8 * d.toReal) ^ (r + 2) * (8 / U) ^ (r + 1)) ≤
      (22528 * d.toReal ^ 2) / U :=
  Proofs.sec_5_excursion_series_bound d U hU

/-- Proposition 5.1 core: Monotonicity and increment bound on `T_p - C_w p / U` imply
`T_h - C_w h / U ≤ T_p - C_w p / U + (3 U / 4) q` whenever `p + q ≥ h`. -/
theorem sec_5_winding_exponent_min
    (T : ℕ → ℝ) (U C_adj C_w : ℝ) (h p q : ℕ)
    (hC_adj : 0 ≤ C_adj) (hC_w : 0 ≤ C_w)
    (hU_lo : 4 * C_adj + 4 * C_w ≤ U) (hU_ge1 : 1 ≤ U)
    (hstep : ∀ j : ℕ, j < max h p → |T (j + 1) - T j - U / 2| ≤ C_adj)
    (hpq : h ≤ p + q) :
    T h - C_w * (h : ℝ) / U ≤ T p - C_w * (p : ℝ) / U + (3 * U / 4) * (q : ℝ) :=
  Proofs.sec_5_winding_exponent_min T U C_adj C_w h p q hC_adj hC_w hU_lo hU_ge1 hstep hpq

/-- Theorem 1.2 core: Error dominance `U^{-2/(d+1)} = o(R^{-2})` since `2/(d+1) > 2/(d+2)`. -/
theorem sec_5_error_dominance_over_R (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      U ^ (-(2 : ℝ) / (d.toReal + 1)) ≤ ε * (polaronR d U) ^ (-(2 : ℝ)) :=
  Proofs.sec_5_error_dominance_over_R d ε hε

/-- Section 6.2 core: `r ↦ λ r^{-2} + a ω_d r^d` attains its strict unique global minimum on
`(0, ∞)` at `r_* = (2 λ / (d a ω_d))^{1 / (d + 2)}`. -/
theorem sec_6_2_ball_energy_unique_min
    (d : Dim) (lam a omega_d : ℝ) (hlam : 0 < lam) (ha : 0 < a) (homega : 0 < omega_d) :
    0 < optimalRadius d lam a omega_d ∧
    0 < optimalEnergy d lam a omega_d ∧
    (∀ r : ℝ, 0 < r → optimalEnergy d lam a omega_d ≤ ballEnergy d lam a omega_d r) ∧
    (∀ r : ℝ, 0 < r → ballEnergy d lam a omega_d r = optimalEnergy d lam a omega_d →
      r = optimalRadius d lam a omega_d) :=
  Proofs.sec_6_2_ball_energy_unique_min d lam a omega_d hlam ha homega

/-- Section 6.3 core: Exact scaling equivalence for two-hole continuum binding:
`optimalEnergy d (λ_1 + λ_2) a ω_d < 2 * optimalEnergy d λ_1 a ω_d ↔ 1 + λ_2 / λ_1 < 2^{1 + 2/d}`. -/
theorem sec_6_3_binding_criterion_iff
    (d : Dim) (lam1 lam2 a omega_d : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (ha : 0 < a) (homega : 0 < omega_d) :
    optimalEnergy d (lam1 + lam2) a omega_d < 2 * optimalEnergy d lam1 a omega_d ↔
      1 + lam2 / lam1 < (2 : ℝ) ^ (1 + 2 / d.toReal) :=
  Proofs.sec_6_3_binding_criterion_iff d lam1 lam2 a omega_d h1 h2 ha homega

/-- Section 6.3 core (2D Bessel strict binding): `J_0 > 0` on `[0, 2.40]`, `J_1 > 0` on `(0, 2.40]`,
`J_1(3.84) < 0`, hence `J_1` has a root in `(2.40, 3.84)`, and every `j_{0,1} > 2.40`,
`0 < j_{1,1} < 3.84` obeys `1 + (j_{1,1} / j_{0,1})^2 < 2^{1 + 2/2} = 4`. -/
theorem sec_6_3_bessel_2d_binding_strict :
    (∀ x : ℝ, 0 ≤ x → x ≤ (240 : ℝ) / 100 → 0 < besselJ 0 x) ∧
    (∀ x : ℝ, 0 < x → x ≤ (240 : ℝ) / 100 → 0 < besselJ 1 x) ∧
    besselJ 1 ((384 : ℝ) / 100) < 0 ∧
    (∃ y : ℝ, (240 : ℝ) / 100 < y ∧ y < (384 : ℝ) / 100 ∧ besselJ 1 y = 0) ∧
    (∀ j01 j11 : ℝ, (240 : ℝ) / 100 < j01 → 0 < j11 → j11 < (384 : ℝ) / 100 →
      1 + j11 ^ 2 / j01 ^ 2 < (2 : ℝ) ^ (1 + 2 / Dim.d2.toReal)) :=
  Proofs.sec_6_3_bessel_2d_binding_strict

/-- Section 6.3 core (3D spherical Bessel strict binding): `sin π - π cos π > 0` and
`sin(4.50) - 4.50 cos(4.50) < 0`, hence there exists a root `k_{1,1} ∈ (π, 4.50)`, and every
`0 < k_{1,1} < 4.50` obeys `1 + (k_{1,1} / π)^2 < 2^{1 + 2/3}`. -/
theorem sec_6_3_spherical_bessel_3d_binding_strict :
    0 < sphericalBesselFn Real.pi ∧
    sphericalBesselFn ((450 : ℝ) / 100) < 0 ∧
    (∃ k11 : ℝ, Real.pi < k11 ∧ k11 < (450 : ℝ) / 100 ∧ sphericalBesselFn k11 = 0) ∧
    (∀ k11 : ℝ, 0 < k11 → k11 < (450 : ℝ) / 100 →
      1 + k11 ^ 2 / Real.pi ^ 2 < (2 : ℝ) ^ (1 + 2 / Dim.d3.toReal)) :=
  Proofs.sec_6_3_spherical_bessel_3d_binding_strict

/-- Section 7.1 core: From `Δ ‖Q ψ‖^2 ≤ ‖Q H' P‖ ‖Q ψ‖ ‖P ψ‖` with spectral gap `Δ > 0`,
deduce `‖Q ψ‖ ≤ (‖Q H' P‖ / Δ) ‖P ψ‖`. -/
theorem sec_7_1_projected_eigenvalue_bound
    (gap opNorm qNorm pNorm : ℝ)
    (hgap : 0 < gap) (hop : 0 ≤ opNorm) (hq : 0 ≤ qNorm) (hp : 0 ≤ pNorm)
    (heig : gap * qNorm ^ 2 ≤ opNorm * qNorm * pNorm) :
    qNorm ≤ (opNorm / gap) * pNorm :=
  Proofs.sec_7_1_projected_eigenvalue_bound gap opNorm qNorm pNorm hgap hop hq hp heig

/-- Section 7.3 core: Angular transport identity and nonnegativity on any two complex-weighted
amplitude pairs: `‖f - g‖^2 - (‖f‖ - ‖g‖)^2 = 2 (‖f‖ ‖g‖ - Re⟨f, g⟩) ≥ 0`. -/
theorem sec_7_3_angular_transport_identity
    (norm_f norm_g re_inner : ℝ) (hf : 0 ≤ norm_f) (hg : 0 ≤ norm_g)
    (hcs : re_inner ≤ norm_f * norm_g) :
    (norm_f ^ 2 + norm_g ^ 2 - 2 * re_inner) - (norm_f - norm_g) ^ 2 =
      2 * (norm_f * norm_g - re_inner) ∧
    0 ≤ 2 * (norm_f * norm_g - re_inner) :=
  Proofs.sec_7_3_angular_transport_identity norm_f norm_g re_inner hf hg hcs

/-- Section 8 core: For every `0 ≤ A ≤ 1`, the map `θ ↦ arccos(A cos θ)` is `1`-Lipschitz on
`[0, π / 2]`. -/
theorem sec_8_arccos_cos_lipschitz
    (A θ₁ θ₂ : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (h10 : 0 ≤ θ₁) (h1p : θ₁ ≤ Real.pi / 2)
    (h20 : 0 ≤ θ₂) (h2p : θ₂ ≤ Real.pi / 2) :
    |Real.arccos (A * Real.cos θ₁) - Real.arccos (A * Real.cos θ₂)| ≤ |θ₁ - θ₂| :=
  Proofs.sec_8_arccos_cos_lipschitz A θ₁ θ₂ hA0 hA1 h10 h1p h20 h2p

/-- Section 8 core: Failure-probability product bound `1 - ∏_{x ∈ X} cos^2(α x) ≤ ∑_{x ∈ X} sin^2(α x)`. -/
theorem sec_8_prod_cos_sq_bound
    {ι : Type*} (X : Finset ι) (α : ι → ℝ) :
    1 - ∏ x ∈ X, (Real.cos (α x)) ^ 2 ≤ ∑ x ∈ X, (Real.sin (α x)) ^ 2 :=
  Proofs.sec_8_prod_cos_sq_bound X α

/-- Section 8 core: Positive saturated volume fraction bounds from `a p ≤ C_seg c` and
`∀ b > 0, c b^d ≤ C_poinc c b^{d+2} + 2 p`. -/
theorem sec_8_positive_fraction_algebra
    (d : Dim) (a C_seg C_poinc : ℝ)
    (ha : 0 < a) (hseg : 0 < C_seg) (hpoinc : 0 < C_poinc) :
    ∃ (c₀ c_lo C_hi : ℝ), 0 < c₀ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      ∀ (c p : ℝ), 0 < c → c < c₀ →
        a * p ≤ C_seg * c →
        (∀ b : ℝ, 0 < b → c * b ^ d.toReal ≤ C_poinc * c * b ^ (d.toReal + 2) + 2 * p) →
        c_lo * c ≤ p ∧ p ≤ C_hi * c ∧ C_hi * c < 1 :=
  Proofs.sec_8_positive_fraction_algebra d a C_seg C_poinc ha hseg hpoinc

/-! ### Part IV: Non-Vacuity / Consistency Witness -/

/-- Consistency check for the abstract hypothesis record: for both `d = 2` and `d = 3`, there
exists a concrete `HubbardTheory d` with inhabited ground-state and pinned-ground-state families
satisfying every field of `PaperInputs`. (This attests consistency of the hypothesis record, not
existence of the physical Hubbard or `t-J` Hamiltonians.) -/
theorem hubbard_theory_nonvacuous (d : Dim) :
    ∃ (M : HubbardTheory d),
      (∀ (m : Model) (L : ℕ) (U : ℝ) (h : ℕ), Nonempty (M.GroundState m L U h)) ∧
      (∀ (m : Model) (L : ℕ) (U lam : ℝ), Nonempty (M.PinnedGroundState m L U lam)) ∧
      Nonempty (PaperInputs M) :=
  Proofs.hubbard_theory_nonvacuous_of d
    Proofs.bessel_2d_first_zeros_exist
    (fun lam hlam =>
      let h := Proofs.sec_6_2_ball_energy_unique_min d lam 1 1 hlam zero_lt_one zero_lt_one
      ⟨h.2.1, h.2.2.1⟩)

end HubbardCoexistence
