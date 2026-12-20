-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Model
public import HubbardCoexistence.Defs.SpinCore

@[expose] public section

namespace HubbardCoexistence

/-!
### Explicit Mathematical Inputs (`PaperInputs`)

Every unformalized many-body, functional-analytic, Sobolev, or external-paper ingredient enters
explicitly as a named field below rather than as a global postulate. Outside citations (notably
T. Grover, *Rigorous lower bound on the Mott gap in the Hubbard model on arbitrary graphs*,
arXiv:2612.19847v1, Eqs. (2) and (4)--(7)) are attributed where used.
-/

/-- External input from T. Grover, arXiv:2612.19847v1, Eq. (2): at zero magnetic field and
`U > 4 (1 + √2) d` (since the hopping-magnitude operator norm is at most `2 d`), the unrestricted
Hubbard ground energy equals the half-filled ground energy `G = E_0`. -/
structure GroverInputs {d : Dim} (M : HubbardTheory d) where
  half_filled_bottom :
    ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L →
      4 * (1 + Real.sqrt 2) * d.toReal < U →
      M.G L U = M.E L U 0

/-- Projected `t-J` kinetic/exchange inputs from Sections 2 and 3 (Lemma 2.1, Lemma 3.1,
and the dimer-replacement / polarized-cube bounds used to prove Proposition 3.2). -/
structure KineticExclusionInputs {d : Dim} (M : HubbardTheory d) where
  /-- Ground-state kinetic cost `k` and exchange deficit `D_ex` for projected `t-J` at `(L, U, h)`. -/
  k_ground : ℕ → ℝ → ℕ → ℝ
  D_ex_ground : ℕ → ℝ → ℕ → ℝ
  hk_nonneg : ∀ L U h, 0 ≤ k_ground L U h
  hDex_nonneg : ∀ L U h, 0 ≤ D_ex_ground L U h
  /-- Exact excess decomposition `Y_h = k + J D_ex` (Section 3). -/
  excess_decomp :
    ∀ (L : ℕ) (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → 1 ≤ h → h ≤ torusSites d L →
      M.Y L U h = k_ground L U h + exchangeJ U * D_ex_ground L U h
  /-- Lemma 2.1 consequence on `n^d` partitioned boxes for `h ≥ 2`: `k ≥ c_excl h δ^{2/d}`. -/
  c_excl : ℝ
  hc_excl_pos : 0 < c_excl
  exclusion_density_bound :
    ∀ (L : ℕ) (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → 2 ≤ h → h ≤ torusSites d L →
      c_excl * (h : ℝ) * (holeDensity d L h) ^ ((2 : ℝ) / d.toReal) ≤ k_ground L U h
  /-- Lemma 3.1 + dimer replacement on boxes of side `b = ⌊R⌋` (Section 3, proof of Proposition 3.2):
  `D_ex ≥ c_dim R^d h - C_plaq R^{d+2} k`. -/
  R_cross : ℝ
  C_box : ℝ
  c_dim : ℝ
  C_plaq : ℝ
  hR_cross_pos : 0 < R_cross
  hC_box_pos : 0 < C_box
  hc_dim_pos : 0 < c_dim
  hC_plaq_pos : 0 < C_plaq
  dimer_plaquette_lower :
    ∀ (L : ℕ) (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U →
      R_cross ≤ polaronR d U → C_box * polaronR d U ≤ (L : ℝ) →
      1 ≤ h → h ≤ torusSites d L →
      c_dim * (polaronR d U) ^ d.toReal * (h : ℝ) -
        C_plaq * (polaronR d U) ^ (d.toReal + 2) * k_ground L U h ≤ D_ex_ground L U h
  /-- Disjoint polarized-cube variational trial cost (Section 3, end of proof of Proposition 3.2):
  for any integer cube side `s ≥ 1` fitting `h` disjoint cubes inside `Λ` (`h^{1/d} s ≤ L`),
  placing one hole with first Dirichlet mode in each polarized cube and an undoped maximizer outside
  gives `Y_h ≤ C_upper h (s^{-2} + J s^d)`. -/
  C_upper : ℝ
  hC_upper_pos : 0 < C_upper
  polarized_cubes_trial :
    ∀ (L : ℕ) (U : ℝ) (h s : ℕ), IsEvenTorusSize L → 0 < U →
      1 ≤ h → h ≤ torusSites d L → 1 ≤ s →
      ((h : ℝ) ^ ((1 : ℝ) / d.toReal)) * (s : ℝ) ≤ (L : ℝ) →
      M.Y L U h ≤ C_upper * (h : ℝ) *
        ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ U * (s : ℝ) ^ d.toReal)

/-- Section 4 inputs: local Schrieffer-Wolff rotation (Lemma 4.1), tag-count step bound
(Lemma 4.2), and localized subgraph reduction for any length scale `ℓ ≥ 1` (Proposition 4.3). -/
structure LocalRotationInputs {d : Dim} (M : HubbardTheory d) where
  U_rot : ℝ
  C_adj : ℝ
  C_loc : ℝ
  hU_rot_pos : 1 ≤ U_rot
  hC_adj_pos : 0 < C_adj
  hC_loc_pos : 0 < C_loc
  /-- Lemma 4.2: `|T_{j+1} - T_j - U/2| ≤ C_adj` for `0 ≤ j < N`. -/
  adjacent_tag_step :
    ∀ (L : ℕ) (U : ℝ) (j : ℕ), IsEvenTorusSize L → U_rot ≤ U → j < torusSites d L →
      |M.T L U (j + 1) - M.T L U j - U / 2| ≤ C_adj
  /-- Combined localization + cut-bond reset + Lemma 4.1 subgraph rotation at length scale `ℓ ≥ 1`:
  yields errors `h (ℓ^{-2} + ℓ^{d-1} / U + ℓ^d / U^2)` for `T_h - G` and additionally `h / U` for `E_h - E_0`. -/
  localized_lower_T :
    ∀ (L : ℕ) (U : ℝ) (h : ℕ) (ell : ℝ),
      IsEvenTorusSize L → U_rot ≤ U → 1 ≤ h → h ≤ torusSites d L → 1 ≤ ell →
      shiftB (M.F L U h) (M.F L U 0) U h -
        C_loc * (h : ℝ) * (ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2) ≤
      M.T L U h - M.G L U
  localized_upper_E :
    ∀ (L : ℕ) (U : ℝ) (h : ℕ) (ell : ℝ),
      IsEvenTorusSize L → U_rot ≤ U → 1 ≤ h → h ≤ torusSites d L → 1 ≤ ell →
      M.E L U h - M.E L U 0 ≤
        shiftB (M.F L U h) (M.F L U 0) U h +
          C_loc * (h : ℝ) *
            (ell ^ (-(2 : ℝ)) + ell ^ (d.toReal - 1) / U + ell ^ d.toReal / U ^ 2 + 1 / U)

/-- Section 5 inputs: paper's many-vacancy marked-curve expansion and time-lift excursion
integration (using the defect-curve conventions of Grover arXiv:2612.19847v1 Eqs. (4)--(7)),
yielding the canonical partition-function trace bound in terms of
`T_p - C_w p / U + (3 U / 4) q` (Proposition 5.1). -/
structure WindingExpansionInputs {d : Dim} (M : HubbardTheory d) where
  U_wind : ℝ
  C_wind : ℝ
  hU_wind_pos : 1 ≤ U_wind
  hC_wind_pos : 0 < C_wind
  /-- If every `(p, q)` with `0 ≤ p, q ≤ N` and `p + q ≥ h` satisfies
  `B ≤ T_p - C_wind p / U + (3 U / 4) q`, then the `β → ∞` limit of `-β^{-1} log Z_h(β)`
  gives `B ≤ E_h` (the final two lines of Proposition 5.1's proof). -/
  partition_beta_limit :
    ∀ (L : ℕ) (U : ℝ) (h : ℕ) (B : ℝ),
      IsEvenTorusSize L → U_wind ≤ U → 1 ≤ h → h ≤ torusSites d L →
      (∀ p q : ℕ, p ≤ torusSites d L → q ≤ torusSites d L → h ≤ p + q →
        B ≤ M.T L U p - C_wind * (p : ℝ) / U + (3 * U / 4) * (q : ℝ)) →
      B ≤ M.E L U h

/-- Section 6 inputs: continuum Dirichlet eigenvalue identifications on the unit ball `B_1`,
smooth exchange measurement + open-cube continuum compactness (Proposition 6.2),
torus box localization, polarized-ball upper trials (`j = 1, 2`), and particle-hole symmetry. -/
structure ContinuumBallInputs {d : Dim} (M : HubbardTheory d) where
  /-- Separation of variables on `B_1 ⊂ ℝ^d`:
  for `d = 2`, `λ_1(B_1) = j_{0,1}^2` (first positive zero of `J_0`) and `λ_2(B_1) ≤ j_{1,1}^2`
  (first positive zero of `J_1`); for `d = 3`, `λ_1(B_1) = π^2` and `λ_2(B_1) ≤ k_{1,1}^2`
  for any positive root `k_{1,1}` of `sin x - x cos x = 0` in `(π, 4.50)`. -/
  bessel_2d_eigenvalues :
    d = .d2 →
      ∃ j01 j11 : ℝ, 0 < j01 ∧ 0 < j11 ∧
        (∀ x : ℝ, 0 ≤ x → x < j01 → 0 < besselJ 0 x) ∧ besselJ 0 j01 = 0 ∧
        besselJ 1 j11 = 0 ∧ (∀ y : ℝ, 0 < y → besselJ 1 y = 0 → j11 ≤ y) ∧
        M.lam1 = j01 ^ 2 ∧ M.lam2 ≤ j11 ^ 2
  bessel_3d_eigenvalues :
    d = .d3 →
      M.lam1 = Real.pi ^ 2 ∧
      (∀ k11 : ℝ, Real.pi < k11 → k11 < 4.50 → sphericalBesselFn k11 = 0 → M.lam2 ≤ k11 ^ 2)
  /-- Section 6.3 + Proposition 6.2 lower bound: for every `ε > 0`, as `R → ∞` and `L / R → ∞`,
  `R^2 Y_1 ≥ C_1 - ε` (combining torus localization at side `⌈M R⌉` with Proposition 6.2). -/
  one_hole_lower_tJ :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U →
        R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
        M.C1 - ε ≤ (polaronR d U) ^ 2 * M.Y L U 1
  /-- Polarized ball upper bound for `j = 1` (Section 6.3): for any `r > 0` and `ε > 0`,
  eventually `R^2 Y_1 ≤ ballEnergy d λ_1 a ω_d r + ε`. -/
  one_hole_upper_tJ :
    ∀ (r ε : ℝ), 0 < r → 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U →
        R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
        (polaronR d U) ^ 2 * M.Y L U 1 ≤ ballEnergy d M.lam1 M.a M.omega_d r + ε
  /-- Polarized ball upper bound for `j = 2` (Section 6.3): for any `r > 0` and `ε > 0`,
  eventually `R^2 Z_2 ≤ ballEnergy d (λ_1 + λ_2) a ω_d r + ε` for both models. -/
  two_hole_upper :
    ∀ (m : Model) (r ε : ℝ), 0 < r → 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U →
        R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
        (polaronR d U) ^ 2 * M.Z m L U 2 ≤ ballEnergy d (M.lam1 + M.lam2) M.a M.omega_d r + ε
  /-- Particle-hole symmetry `c_{iσ} ↦ (-1)^{∑_j i_j} c_{iσ}^†` on even bipartite tori gives `E_{-1} = E_1`. -/
  particle_hole_sym :
    ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U → M.E_plus1 L U = M.E L U 1

/-- Section 7 inputs: localized projected one-hole box stability (`eq:pinbox` + Proposition 6.2),
physical-to-projected transfer bounds (`eq:pinQ`), and loop-3-cycle singlet suppression
feeding into the pinned vacancy density, net deficit, and total spin limits. -/
structure PinnedDropletInputs {d : Dim} (M : HubbardTheory d) where
  /-- `L^1([-M_box, M_box]^d)` error between the localized projected one-hole vector `u / ‖u‖`
  and `φ^2` on the concentric box `B` (Proposition 6.2 applied to `eq:pinbox`). -/
  projVacancyL1Err : ∀ (m : Model) (L : ℕ) (U lam : ℝ), M.PinnedGroundState m L U lam → ℝ → ℝ
  /-- Physical-to-projected transfer error arising from `Q ψ` and `u / ‖u‖ - ψ` (`eq:pinQ`). -/
  defectTransferErr : ∀ (m : Model) (L : ℕ) (U lam : ℝ), M.PinnedGroundState m L U lam → ℝ → ℝ
  /-- Projected box `L^1` stability (`eq:pinbox` + Proposition 6.2) at fixed `λ > 0`. -/
  proj_box_stability :
    ∀ (m : Model) (lam M_box ε : ℝ), 0 < lam → 0 < M_box → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |projVacancyL1Err m L U lam ψ M_box| < ε
  /-- Vanishing of the `Q ψ` / localization transfer error at fixed `λ > 0` in the joint limit. -/
  defect_transfer_vanishes :
    ∀ (m : Model) (lam M_box ε : ℝ), 0 < lam → 0 < M_box → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |defectTransferErr m L U lam ψ M_box| < ε
  /-- Triangle-inequality transfer from localized projected vector `u / ‖u‖` to physical vacancy
  probability and expected net deficit (Section 7.2). -/
  vacancy_transfer_bound :
    ∀ (m : Model) (L : ℕ) (U lam M_box : ℝ) (ψ : M.PinnedGroundState m L U lam),
      |M.pinnedVacancyL1Err m L U lam ψ M_box| ≤
        |projVacancyL1Err m L U lam ψ M_box| + |defectTransferErr m L U lam ψ M_box|
  deficit_transfer_bound :
    ∀ (m : Model) (L : ℕ) (U lam M_box : ℝ) (ψ : M.PinnedGroundState m L U lam),
      |M.pinnedDeficitL1Err m L U lam ψ M_box| ≤
        |projVacancyL1Err m L U lam ψ M_box| + 2 * |defectTransferErr m L U lam ψ M_box|
  /-- Normalized squared total spin `|D|^{-2} ⟨(∑_{i ∈ D} S_i)^2⟩` in the localized projected
  one-hole vector `u / ‖u‖` (Section 7.3). -/
  projTotalSpinSq : ∀ (m : Model) (L : ℕ) (U lam : ℝ), M.PinnedGroundState m L U lam → ℝ
  /-- Average pair singlet expectation `|D|^{-2} ∑_{p ≠ q ∈ D} ⟨P_{pq}⟩` in `u / ‖u‖`. -/
  avgPairSinglet : ∀ (m : Model) (L : ℕ) (U lam : ℝ), M.PinnedGroundState m L U lam → ℝ
  /-- Section 7.3 loop-3-cycle bound: average pair singlet expectation in `D` vanishes as `R, L/R → ∞`. -/
  pinned_singlet_vanishes :
    ∀ (m : Model) (lam ε : ℝ), 0 < lam → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |avgPairSinglet m L U lam ψ| < ε
  /-- Exact `O(1/|D|)` spin-singlet decomposition on the projected one-hole vector `u / ‖u‖`
  (Section 7.3), once `D` fits in a non-wrapping chart (`R_spin ≤ R`, `M_spin R ≤ L`). -/
  R_spin : ℝ
  M_spin : ℝ
  C_diag : ℝ
  hR_spin_pos : 0 < R_spin
  hM_spin_pos : 0 < M_spin
  hC_diag_pos : 0 < C_diag
  proj_total_spin_decomp :
    ∀ (m : Model) (L : ℕ) (U lam : ℝ) (ψ : M.PinnedGroundState m L U lam),
      IsEvenTorusSize L → 0 < U → 0 < lam →
      R_spin ≤ polaronR d U → M_spin * polaronR d U ≤ (L : ℝ) →
      |projTotalSpinSq m L U lam ψ - (1 / 4 - avgPairSinglet m L U lam ψ)| ≤
        C_diag / (polaronR d U) ^ d.toReal
  /-- Vanishing transfer error from `u / ‖u‖` to the physical pinned ground state `ψ` at fixed
  `λ > 0` in the joint limit (`‖u / ‖u‖ - ψ‖ = o(1)` and `|D|^{-2} (∑_{p ∈ D} S_p)^2` bounded). -/
  spin_physical_transfer :
    ∀ (m : Model) (lam ε : ℝ), 0 < lam → 0 < ε →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
        ∀ (L : ℕ) (U : ℝ) (ψ : M.PinnedGroundState m L U lam),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) →
          |M.pinnedTotalSpinSq m L U lam ψ - projTotalSpinSq m L U lam ψ| < ε

/-- Section 8 inputs: random-field compactness, variational healing (`s ∈ {0, a}` a.e.),
and conditional-state extraction on the lower (`s = 0`) and upper (`s = a`) events for a
joint-limit sequence. -/
structure LocalPhaseInputs {d : Dim} (M : HubbardTheory d) where
  /-- Upper bound constant `C_seg` in `𝔼[a - s] ≤ C_seg c` and lower-fraction constant `C_poinc`
  from Poincaré + excess control (`eq:excess`, Section 8). -/
  C_seg : ℝ
  C_poinc : ℝ
  hC_seg_pos : 0 < C_seg
  hC_poinc_pos : 0 < C_poinc
  /-- Given any joint-limit sequence converging locally to `ω` with `0 < c < 1`, Section 8's
  random-field compactness, variational healing, and conditional sampling extract a weight
  `p ∈ [0, 1]` and two translation-invariant conditional spin states `ω_lo`, `ω_hi` satisfying
  pointwise weighted evaluation on every finite window `w : ℕ`, nearest-neighbour singlet sums
  `bondSingletSum ω_lo = 0` and `bondSingletSum ω_hi = a`, `a p ≤ C_seg c`, and
  `c b^d ≤ C_poinc c b^{d+2} + 2 p` for all `b > 0`. -/
  joint_field_extraction :
    ∀ (m : Model) (c : ℝ) (Lseq : ℕ → ℕ) (Useq : ℕ → ℝ) (hseq : ℕ → ℕ)
      (ψseq : ∀ n : ℕ, M.GroundState m (Lseq n) (Useq n) (hseq n))
      (ω : M.spin.SpinState),
      0 < c → c < 1 →
      IsJointCoexistenceSeq d c Lseq Useq hseq →
      M.spin.LocalLimit (fun n => M.avgSpin m (Lseq n) (Useq n) (hseq n) (ψseq n)) ω →
      ∃ (p : ℝ) (ω_lo ω_hi : M.spin.SpinState),
        0 ≤ p ∧ p ≤ 1 ∧
        M.spin.IsTranslationInvariant ω_lo ∧ M.spin.IsTranslationInvariant ω_hi ∧
        M.spin.bondSingletSum ω_lo = 0 ∧ M.spin.bondSingletSum ω_hi = M.a ∧
        (∀ w : ℕ, M.spin.eval ω w = p * M.spin.eval ω_lo w + (1 - p) * M.spin.eval ω_hi w) ∧
        M.a * p ≤ C_seg * c ∧
        (∀ b : ℝ, 0 < b → c * b ^ d.toReal ≤ C_poinc * c * b ^ (d.toReal + 2) + 2 * p)

/-- Bundled explicit mathematical inputs across all sections of the paper. -/
structure PaperInputs {d : Dim} (M : HubbardTheory d) where
  grover : GroverInputs M
  kinetic : KineticExclusionInputs M
  rotation : LocalRotationInputs M
  winding : WindingExpansionInputs M
  ball : ContinuumBallInputs M
  pin : PinnedDropletInputs M
  phase : LocalPhaseInputs M

end HubbardCoexistence
