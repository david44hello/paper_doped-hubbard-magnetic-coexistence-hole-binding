-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4` (Section 1.1). -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- Polaron length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)

/-- Atomic plus projected shift `b_h = U h / 2 + F_h - F_0` (Proposition 4.3). -/
def shiftB (F_h F_0 U : ℝ) (h : ℕ) : ℝ :=
  U * (h : ℝ) / 2 + F_h - F_0

/-- Continuum ball variational objective `λ r^{-2} + a ω_d r^d` (Section 1.4, Section 6.2). -/
def ballEnergy (d : Dim) (lam a omega_d r : ℝ) : ℝ :=
  lam * r ^ (-(2 : ℝ)) + a * omega_d * r ^ d.toReal

/-- Unique positive minimizer `r_* = (2 λ / (d a ω_d))^{1 / (d + 2)}` of `ballEnergy`. -/
def optimalRadius (d : Dim) (lam a omega_d : ℝ) : ℝ :=
  (2 * lam / (d.toReal * a * omega_d)) ^ ((1 : ℝ) / (d.toReal + 2))

/-- Optimal continuum energy `C(λ) = ballEnergy d λ a ω_d (optimalRadius d λ a ω_d)`. -/
def optimalEnergy (d : Dim) (lam a omega_d : ℝ) : ℝ :=
  ballEnergy d lam a omega_d (optimalRadius d lam a omega_d)

/-- Abstract carrier of local spin-`1/2` states on `ℤ^d` tested on a countable basis of finite windows. -/
structure SpinStateTheory (d : Dim) where
  SpinState : Type
  mix : ℝ → SpinState → SpinState → SpinState
  IsTranslationInvariant : SpinState → Prop
  IsSaturated : SpinState → Prop
  bondSingletSum : SpinState → ℝ
  eval : SpinState → ℕ → ℝ
  eval_mix : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (ω₁ ω₂ : SpinState) (w : ℕ),
    eval (mix p ω₁ ω₂) w = p * eval ω₁ w + (1 - p) * eval ω₂ w
  eval_ext : ∀ (ω₁ ω₂ : SpinState), (∀ w : ℕ, eval ω₁ w = eval ω₂ w) → ω₁ = ω₂
  /-- Nearest-neighbour zero-singlet criterion (Section 8): a translation-invariant spin-`1/2` state
  whose nearest-neighbour bond singlet sum vanishes is supported on the totally symmetric spin
  subspace on every finite window, hence saturated. -/
  zero_singlet_implies_saturated :
    ∀ (ω : SpinState), IsTranslationInvariant ω → bondSingletSum ω = 0 → IsSaturated ω

/-- An antiferromagnetic energy minimizer: translation-invariant spin state with `∑_{j=1}^d ⟨P_{0,e_j}⟩ = a`. -/
def SpinStateTheory.IsAFMinimizer {d : Dim} (S : SpinStateTheory d) (a : ℝ) (ω : S.SpinState) : Prop :=
  S.IsTranslationInvariant ω ∧ S.bondSingletSum ω = a

/-- Convergence of a sequence of spin states on every finite local spin window. -/
def SpinStateTheory.LocalLimit {d : Dim} (S : SpinStateTheory d)
    (seq : ℕ → S.SpinState) (ω : S.SpinState) : Prop :=
  ∀ (w : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    |S.eval (seq n) w - S.eval ω w| < ε

/-- Main mathematical data for the doped Hubbard and projected `t-J` models on even tori `Λ = (ℤ/Lℤ)^d`. -/
structure HubbardTheory (d : Dim) where
  /-- Undoped Heisenberg exchange constant `a = lim A(Λ) / N > 0`. -/
  a : ℝ
  ha_pos : 0 < a
  /-- First and second Dirichlet eigenvalues of `-Δ` on the unit Euclidean ball `B_1 ⊂ ℝ^d`, and its volume `|B_1|`. -/
  lam1 : ℝ
  lam2 : ℝ
  omega_d : ℝ
  hlam1_pos : 0 < lam1
  hlam2_pos : 0 < lam2
  homega_pos : 0 < omega_d
  /-- Hubbard ground energy `E_h(L, U)` at `N - h` electrons. -/
  E : ℕ → ℝ → ℕ → ℝ
  /-- Hubbard ground energy `E_{-1}(L, U)` at `N + 1` electrons (one added electron). -/
  E_plus1 : ℕ → ℝ → ℝ
  /-- Unrestricted Hubbard ground energy `G(L, U)`. -/
  G : ℕ → ℝ → ℝ
  /-- Projected `t-J` ground energy `F_h(L, U)` at `h` holes. -/
  F : ℕ → ℝ → ℕ → ℝ
  /-- Auxiliary `m`-tag ground energy `T_m(L, U)` with `T_0 = G`. -/
  T : ℕ → ℝ → ℕ → ℝ
  hT0 : ∀ (L : ℕ) (U : ℝ), T L U 0 = G L U
  /-- Local spin-`1/2` state space on `ℤ^d`. -/
  spin : SpinStateTheory d
  /-- Ground states at `(model, L, U, h)` and their translation-averaged local spin states. -/
  GroundState : Model → ℕ → ℝ → ℕ → Type
  avgSpin : ∀ (m : Model) (L : ℕ) (U : ℝ) (h : ℕ), GroundState m L U h → spin.SpinState
  /-- Ground states of the one-hole model pinned by `-λ R^{-2} ∑_{i ∈ D} (1 - n_i)`. -/
  PinnedGroundState : Model → ℕ → ℝ → ℝ → Type
  /-- For any compact cutoff `M > 0`, `L^1([-M,M]^d)` distance between rescaled vacancy probability and `φ^2`. -/
  pinnedVacancyL1Err : ∀ (m : Model) (L : ℕ) (U lam : ℝ), PinnedGroundState m L U lam → ℝ → ℝ
  /-- For any compact cutoff `M > 0`, `L^1([-M,M]^d)` distance between rescaled net deficit and `φ^2`. -/
  pinnedDeficitL1Err : ∀ (m : Model) (L : ℕ) (U lam : ℝ), PinnedGroundState m L U lam → ℝ → ℝ
  /-- Normalized squared total spin `|D|^{-2} ⟨(∑_{i ∈ D} S_i)^2⟩` in the pinned ball `D = R D_* ∩ ℤ^d`. -/
  pinnedTotalSpinSq : ∀ (m : Model) (L : ℕ) (U lam : ℝ), PinnedGroundState m L U lam → ℝ

/-- Convenience accessor for `X_h(L, U)` in a `HubbardTheory`. -/
def HubbardTheory.X {d : Dim} (M : HubbardTheory d) (L : ℕ) (U : ℝ) (h : ℕ) : ℝ :=
  excessX d (M.E L U h) (M.E L U 0) U h

/-- Convenience accessor for `Y_h(L, U)` in a `HubbardTheory`. -/
def HubbardTheory.Y {d : Dim} (M : HubbardTheory d) (L : ℕ) (U : ℝ) (h : ℕ) : ℝ :=
  excessY d (M.F L U h) (M.F L U 0) h

/-- Convenience accessor for `Z_h(L, U)` selecting `X_h` for Hubbard and `Y_h` for projected `t-J`. -/
def HubbardTheory.Z {d : Dim} (M : HubbardTheory d) (m : Model) (L : ℕ) (U : ℝ) (h : ℕ) : ℝ :=
  match m with
  | .hubbard => M.X L U h
  | .tJ => M.Y L U h

/-- One-hole continuum constant `C_1 = min_{r > 0} { λ_1(B_r) + a |B_r| }`. -/
def HubbardTheory.C1 {d : Dim} (M : HubbardTheory d) : ℝ :=
  optimalEnergy d M.lam1 M.a M.omega_d

/-- Two-hole polarized-ball continuum constant `C_2 = min_{r > 0} { (λ_1(B_r) + λ_2(B_r)) + a |B_r| }`. -/
def HubbardTheory.C2 {d : Dim} (M : HubbardTheory d) : ℝ :=
  optimalEnergy d (M.lam1 + M.lam2) M.a M.omega_d

/-- Thermodynamic local spin limit at fixed density `δ ∈ (0, 1)` and coupling `U > 0` for model `m`. -/
def HubbardTheory.IsThermoLocalLimit {d : Dim} (M : HubbardTheory d)
    (m : Model) (δ U : ℝ) (ω : M.spin.SpinState) : Prop :=
  ∃ (Lseq : ℕ → ℕ) (hseq : ℕ → ℕ) (ψseq : ∀ n : ℕ, M.GroundState m (Lseq n) U (hseq n)),
    (∀ n : ℕ, IsEvenTorusSize (Lseq n) ∧ 1 ≤ hseq n ∧ hseq n ≤ torusSites d (Lseq n)) ∧
    (∀ B : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → B ≤ Lseq n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |holeDensity d (Lseq n) (hseq n) - δ| < ε) ∧
    M.spin.LocalLimit (fun n => M.avgSpin m (Lseq n) U (hseq n) (ψseq n)) ω

/-- Joint-limit sequence condition `R(U_n) → ∞`, `L_n / R(U_n) → ∞`, `δ_n R(U_n)^d → c`. -/
def IsJointCoexistenceSeq (d : Dim) (c : ℝ) (Lseq : ℕ → ℕ) (Useq : ℕ → ℝ) (hseq : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, IsEvenTorusSize (Lseq n) ∧ 0 < Useq n ∧ 1 ≤ hseq n ∧ hseq n ≤ torusSites d (Lseq n)) ∧
  (∀ B : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → B ≤ polaronR d (Useq n)) ∧
  (∀ B : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → B * polaronR d (Useq n) ≤ (Lseq n : ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    |holeDensity d (Lseq n) (hseq n) * (polaronR d (Useq n)) ^ d.toReal - c| < ε)

/-- Joint limit `R → ∞` with `L / R → ∞` for a real-valued quantity `f L U` approaching `ℓ`. -/
def JointLimitTo (d : Dim) (f : ℕ → ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ M₀ : ℝ, 0 < M₀ ∧
    ∀ (L : ℕ) (U : ℝ), IsEvenTorusSize L → 0 < U →
      R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ (L : ℝ) → |f L U - ℓ| < ε

end HubbardCoexistence
