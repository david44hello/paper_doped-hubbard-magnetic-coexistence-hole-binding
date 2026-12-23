-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Phase coexistence and hole binding for the Hubbard and projected `t-J` models

The compared statements of *Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model* by Dave Goel:
Theorems 1.1, 1.2 and 1.3 with the remarks on the order of limits and on fixed coupling, and five supporting facts. The file imports Mathlib only.

* First come the definitions: the fermionic Fock space of the torus `(ℤ / Lℤ)^d` with two spin states per site,
  `d = 2` or `3`, the two Hamiltonians, their ground energies and ground states.
* Then come fifteen theorems with open proofs. The library `HubbardCoexistence` proves them.
* No theorem has an outside result as a hypothesis.

Notation: `N = L^d`, `J = 4 / U`, `R = J^(-1/(d+2))`, `E_h` and `F_h` are the ground energies of the Hubbard and the
projected `t-J` Hamiltonian with `N - h` electrons, `X_h = E_h - E_0 - h (U/2 - 2d)` and `Y_h = F_h - F_0 + 2dh`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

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

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.1) -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered repulsive Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Hubbard ground energy `E_{-1}` at `N + 1` electrons on `(ℤ / Lℤ)^d`. -/
def torusEPlus : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L + 1)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h

end Torus

end FockPart

/-! ## Exchange density, Dirichlet eigenvalues and the one-hole constant (Sections 1.1 and 1.4) -/

section ContinuumPart

open scoped BigOperators ContDiff
open MeasureTheory

/-! ### The undoped exchange density -/

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the maximum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density `a = lim A(Λ)/N` along even tori. `section_1_1_exchange_density` below states that
the limit exists and is positive. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

/-! ### Dirichlet eigenvalues -/

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Smooth functions with compact support inside `Ω`. -/
def IsTest (Ω : Set (Space d)) (u : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

/-- Dirichlet energy `∫ |∇u|^2`. -/
def dirichletEnergy (u : Space d → ℝ) : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2

/-- `∫ u^2`. -/
def l2Mass (u : Space d → ℝ) : ℝ := ∫ x, u x ^ 2

/-- The min-max value of `-Δ` over `k`-dimensional spaces of test functions on `Ω`. For `k ≥ 1`, `d ≥ 1` and a
bounded nonempty open set `Ω`, such as a ball of positive radius, it is the `k`-th Dirichlet eigenvalue of `-Δ`
on `Ω`, counted with multiplicity. -/
def dirichletEig (k : ℕ) (Ω : Set (Space d)) : ℝ :=
  sInf {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
    (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}

/-- `λ_1(B_r) + a |B_r|`, for `r > 0`. -/
def dropletEnergy (d : ℕ) (r : ℝ) : ℝ :=
  dirichletEig 1 (Metric.ball (0 : Space d) r) +
    exchangeDensity d * (volume (Metric.ball (0 : Space d) r)).toReal

/-- The one-hole constant `C_1 = min_{r > 0} (λ_1(B_r) + a |B_r|)`, written as an infimum. For `d = 2, 3` it is
attained (`section_1_4_optimal_radius`). -/
def oneHoleConst (d : ℕ) : ℝ := sInf (dropletEnergy d '' Set.Ioi 0)

end ContinuumPart

/-! ## Ground vectors, the pinned models and rescaled densities (Section 1.4) -/

section PinnedPart

open scoped BigOperators InnerProductSpace ContDiff Laplacian
open MeasureTheory

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

section Sites

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Projection onto an empty site, `(1 - n_{x↑})(1 - n_{x↓})`. -/
def vacancyOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 - create (x, 0) * annihilate (x, 0)) * (1 - create (x, 1) * annihilate (x, 1))

/-- The net deficit `∑_{x ∈ D} (1 - n_x)`. -/
def deficitOp (D : Finset V) : Module.End ℂ (Fock (V × Fin 2)) := ∑ x ∈ D, (1 - siteNumber x)

/-- The squared total spin `(∑_{x ∈ D} S_x)^2`. -/
def totalSpinSq (D : Finset V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ a : Fin 3, (∑ x ∈ D, spinOp a x) ^ 2

end Sites

/-- Lattice points of the open ball of radius `ρ ≥ 0` about zero. -/
def latticeBall (d : ℕ) (ρ : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈ρ⌉) ⌈ρ⌉).filter fun x =>
    ∑ j, (x j : ℝ) ^ 2 < ρ ^ 2

/-- Projection of the lattice onto the torus. -/
def toTorus {d : ℕ} (L : ℕ) (x : Fin d → ℤ) : Site d L := fun j => (x j : ZMod L)

section Pin

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- The lattice ball `D = R 𝒟 ∩ ℤ^d`, `𝒟` of radius `r ≥ 0`, placed at the centre of a periodic chart. -/
def pinRegion (r : ℝ) : Finset (Site d.toNat L) :=
  (latticeBall d.toNat (polaronR d U * r)).image (toTorus L)

/-- The pin `-λ R^{-2} ∑_{x ∈ D} (1 - n_x)`. -/
def pinOp (r lam : ℝ) : Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
  ((-(lam / polaronR d U ^ 2) : ℝ) : ℂ) • deficitOp (pinRegion d L U r)

/-- Ground states, pure or mixed, of the pinned one-hole problem, for the Hubbard or the projected `t-J`
model. -/
def IsPinnedGroundState (m : Model) (r lam : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat L) U + pinOp d L U r lam)
      (electronSector _ (torusSites d L - 1)) ρ
  | .tJ => IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U) + pinOp d L U r lam)
      (projectedSpace _ ⊓ electronSector _ (torusSites d L - 1)) ρ

end Pin

/-- A function on the torus as a density on the scale `R`: multiplied by `R^d`, constant on the mesh cells
of side `1/R`. -/
def rescaled {d L : ℕ} (R : ℝ) (f : Site d L → ℝ) (y : Space d) : ℝ :=
  R ^ d * f (toTorus L fun j => ⌊R * y j⌋)

/-- The cube `[-M, M]^d`. -/
def spaceCube (d : ℕ) (M : ℝ) : Set (Space d) := {y | ∀ j, |y j| ≤ M}

/-- The positive normalized first Dirichlet eigenfunction of the ball of radius `r`, extended by zero. -/
def IsGroundMode {d : ℕ} (r : ℝ) (φ : Space d → ℝ) : Prop :=
  Continuous φ ∧ (∀ x ∈ Metric.ball (0 : Space d) r, 0 < φ x) ∧
    (∀ x ∉ Metric.ball (0 : Space d) r, φ x = 0) ∧
    ContDiffOn ℝ 2 φ (Metric.ball (0 : Space d) r) ∧
    (∀ x ∈ Metric.ball (0 : Space d) r,
      (Δ φ) x = -dirichletEig 1 (Metric.ball (0 : Space d) r) * φ x) ∧
    ∫ x, φ x ^ 2 = 1

end PinnedPart

/-! ## Local spin states on `ℤ^d` and translation-averaged limits (Section 1.2) -/

section SpinStatesPart

open scoped BigOperators InnerProductSpace ComplexOrder
open Filter

variable {d : ℕ}

/-- Finite windows of `ℤ^d`. -/
abbrev Window (d : ℕ) : Type := Finset (Fin d → ℤ)

/-- A matrix on the spin configurations of every finite window. -/
abbrev LocalFamily (d : ℕ) : Type :=
  ∀ W : Window d, Matrix (W → Fin 2) (W → Fin 2) ℂ

/-- A state of spins `1/2` on `ℤ^d`: consistent density matrices on all finite windows. -/
def IsSpinState (ω : LocalFamily d) : Prop :=
  (∀ W, (ω W).PosSemidef ∧ (ω W).trace = 1) ∧
    ∀ (W W' : Window d) (hW : W ⊆ W') (σ τ : W → Fin 2),
      ω W σ τ = ∑ σ' : W' → Fin 2, ∑ τ' : W' → Fin 2,
        if (∀ x : W, σ' ⟨x.1, hW x.2⟩ = σ x) ∧ (∀ x : W, τ' ⟨x.1, hW x.2⟩ = τ x) ∧
            (∀ x : W', x.1 ∉ W → σ' x = τ' x) then ω W' σ' τ' else 0

/-- Translation of a window. -/
def shiftWindow (v : Fin d → ℤ) (W : Window d) : Window d := W.image fun x => x + v

/-- Invariance under all lattice translations. -/
def IsTranslationInvariant (ω : LocalFamily d) : Prop :=
  ∀ (v : Fin d → ℤ) (W : Window d) (σ τ : shiftWindow v W → Fin 2),
    ω (shiftWindow v W) σ τ =
      ω W (fun x => σ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩)
        fun x => τ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩

/-- Saturated: on every window the state is supported on the totally symmetric spin subspace. -/
def IsSaturated (ω : LocalFamily d) : Prop :=
  ∀ (W : Window d) (π : Equiv.Perm W) (σ τ : W → Fin 2), ω W (σ ∘ π) τ = ω W σ τ

/-- The bond `{0, e_j}`. -/
def unitBond (j : Fin d) : Window d := {0, Pi.single j 1}

/-- Singlet expectation `⟨P_{0,e_j}⟩ = (1 - ⟨T⟩)/2`, `T` the exchange of the two spins. -/
def bondSinglet (ω : LocalFamily d) (j : Fin d) : ℝ :=
  (1 - (∑ σ : unitBond j → Fin 2, ω (unitBond j)
    (fun x => σ ⟨Pi.single j 1 - x.1, (Finset.mem_insert.mp x.2).elim
      (fun h => Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (h ▸ sub_zero _))))
      (fun h => Finset.mem_insert.mpr (.inl (sub_eq_zero.mpr (Finset.mem_singleton.mp h).symm)))⟩) σ).re) / 2

/-- Antiferromagnetic energy minimizer: translation invariant with `∑_j ⟨P_{0,e_j}⟩ = a`. -/
def IsAFMinimizer (ω : LocalFamily d) : Prop :=
  IsTranslationInvariant ω ∧ ∑ j, bondSinglet ω j = exchangeDensity d

/-- The matrix unit `|s⟩⟨t|` of the spin at a singly occupied site, zero otherwise. -/
def spinUnit {V : Type*} [Fintype V] [DecidableEq V] (x : V) (s t : Fin 2) :
    Module.End ℂ (Fock (V × Fin 2)) := singleOp x * (create (x, s) * annihilate (x, t))

/-- Translation-averaged spin matrix of a state on the torus: the average over `x` of the expectations
`tr (∏_{i ∈ W} |τ_i⟩⟨σ_i| ρ)`, the matrix units acting at the sites `x + i`. This is the spin matrix when
the sites of `W` stay distinct modulo `L`, which holds for every fixed `W` and all large `L`. Only such `L` matter in
the limits. -/
def torusFamily {L : ℕ} [NeZero L] (ρ : Module.End ℂ (Fock (Site d L × Fin 2))) : LocalFamily d :=
  fun W σ τ => ((L : ℂ) ^ d)⁻¹ * ∑ x : Site d L, LinearMap.trace ℂ (Fock (Site d L × Fin 2))
    ((W.attach.toList.map fun i => spinUnit (x + toTorus L i.1) (τ i) (σ i)).prod * ρ)

/-- Convergence on every window. -/
def LocalTendsto (seq : ℕ → LocalFamily d) (ω : LocalFamily d) : Prop :=
  ∀ W σ τ, Tendsto (fun n => seq n W σ τ) atTop (nhds (ω W σ τ))

/-- Ground states, pure or mixed, of the Hubbard or the projected `t-J` model on the torus with `N - h`
electrons. For `h ≤ N` these are the states with `h` holes. (For `h > N` the truncated subtraction gives zero
electrons.) -/
def IsTorusGround (d : Dim) (L : ℕ) [NeZero L] (m : Model) (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat L) U)
      (electronSector _ (torusSites d L - h)) ρ
  | .tJ => IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
      (projectedSpace _ ⊓ electronSector _ (torusSites d L - h)) ρ

/-- Finite-volume data along a sequence: even tori, couplings, hole numbers and ground states. -/
structure GroundSequence (d : Dim) (m : Model) where
  L : ℕ → ℕ
  ne : ∀ n, NeZero (L n)
  even_size : ∀ n, IsEvenTorusSize (L n)
  U : ℕ → ℝ
  U_pos : ∀ n, 0 < U n
  h : ℕ → ℕ
  h_le : ∀ n, h n ≤ torusSites d (L n)
  ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2))
  ground : ∀ n, IsTorusGround d (L n) m (U n) (h n) (ρ n)

/-- The averaged spin matrices along a sequence. -/
def GroundSequence.family {d : Dim} {m : Model} (S : GroundSequence d m) (n : ℕ) :
    LocalFamily d.toNat :=
  haveI := S.ne n
  torusFamily (S.ρ n)

/-- Thermodynamic limit at fixed density `δ` and coupling `U`. -/
def IsThermoLimit (d : Dim) (m : Model) (δ U : ℝ) (ω : LocalFamily d.toNat) : Prop :=
  ∃ S : GroundSequence d m, (∀ n, S.U n = U) ∧ Tendsto S.L atTop atTop ∧
    Tendsto (fun n => holeDensity d (S.L n) (S.h n)) atTop (nhds δ) ∧ LocalTendsto S.family ω

/-- The mixture `p ω_sat + (1 - p) ω_AF` of Theorem 1.1. -/
def IsCoexistenceMixture (d : Dim) (p : ℝ) (ω : LocalFamily d.toNat) : Prop :=
  ∃ ωsat ωAF : LocalFamily d.toNat, IsSpinState ωsat ∧ IsSpinState ωAF ∧
    IsTranslationInvariant ωsat ∧ IsSaturated ωsat ∧ IsAFMinimizer ωAF ∧
    ∀ W, ω W = (p : ℂ) • ωsat W + ((1 - p : ℝ) : ℂ) • ωAF W

end SpinStatesPart

/-! ## The compared theorems -/

section Theorems

open Filter MeasureTheory

/-- **Theorem 1.1 (local coexistence)**, thermodynamic limit first, then `R → ∞` with hole densities `δ > 0` and
`δ R^d → c`, for `0 < c < c₀`. Every such limit of translation-averaged local spin states of ground states, pure or
mixed, of either Hamiltonian is a coexistence mixture with weight `p`, where `cl c ≤ p ≤ Ch c < 1`. The constants
`c₀`, `cl`, `Ch` depend on the dimension only. -/
theorem theorem_1_1_local_coexistence_iterated (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧
    ∀ (m : Model) (c : ℝ) (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      0 < c → c < c₀ → (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) →
      Tendsto (fun k => polaronR d (U k)) atTop atTop →
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) →
      LocalTendsto ω ω' →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω' := by
  sorry

/-- **Theorem 1.1 (local coexistence)**, joint limits `R → ∞`, `L / R → ∞`, `δ R^d → c`, for `0 < c < c₀`. Every
limit of translation-averaged local spin states along such a sequence of ground states, pure or mixed, of either
Hamiltonian is a coexistence mixture with weight `p`, where `cl c ≤ p ≤ Ch c < 1`. The constants depend on the
dimension only. -/
theorem theorem_1_1_local_coexistence_joint (d : Dim) : ∃ c₀ cl Ch : ℝ, 0 < c₀ ∧ 0 < cl ∧ 0 < Ch ∧
    ∀ (m : Model) (c : ℝ) (S : GroundSequence d m) (ω : LocalFamily d.toNat), 0 < c → c < c₀ →
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) →
      LocalTendsto S.family ω →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω := by
  sorry

/-- **Theorem 1.2 (uniform comparison).** The constants depend only on the dimension; the bound holds for every
even `L ≥ 4`, `U ≥ U₀` and `1 ≤ h ≤ N`. -/
theorem theorem_1_2_uniform_comparison (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
      |torusX d L U h - torusY d L U h| ≤ C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  sorry

/-- **Theorem 1.2 (crossover bounds)**, for `Z = X_h` and `Z = Y_h`, for every even `L ≥ 4` with `L ≥ C' R`,
`U ≥ U₀` and `1 ≤ h ≤ N`. The constants depend only on the dimension. -/
theorem theorem_1_2_crossover_bounds (d : Dim) : ∃ U₀ C' c C : ℝ, 0 < U₀ ∧ 0 < C' ∧ 0 < c ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U →
      C' * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L →
      ∀ Z, Z = torusX d L U h ∨ Z = torusY d L U h →
        c * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) ≤ Z / h ∧
        Z / h ≤ C * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) := by
  sorry

/-- **Theorem 1.3 (one-hole asymptotics)**, as `R → ∞` with `L / R → ∞`, on even tori with `L ≥ 4` and for `U > 0`,
uniformly in `L` and `U`. -/
theorem theorem_1_3_one_hole_asymptotic (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      |polaronR d U ^ 2 * torusX d L U 1 - oneHoleConst d.toNat| < ε ∧
      |polaronR d U ^ 2 * torusY d L U 1 - oneHoleConst d.toNat| < ε := by
  sorry

/-- **Theorem 1.3 (two-hole binding)**, as `R → ∞` with `L / R → ∞`, on even tori with `L ≥ 4` and for `U > 0`,
uniformly in `L` and `U`. -/
theorem theorem_1_3_two_hole_binding (d : Dim) :
    ∃ c C R₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ∧
      2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) ∧
      c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ∧
      2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) := by
  sorry

/-- **Theorem 1.3 (charge gap)**, as `R → ∞` with `L / R → ∞`, on even tori with `L ≥ 4` and for `U > 0`, uniformly
in `L` and `U`. -/
theorem theorem_1_3_charge_gap (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      |polaronR d U ^ 2 * (torusE d L U 1 + torusEPlus d L U - 2 * torusE d L U 0 -
          (U - 4 * d.toReal)) - 2 * oneHoleConst d.toNat| < ε := by
  sorry

/-- Theorem 1.3 with the thermodynamic limit taken first: for every `ε > 0`, at every fixed `U` that is large
enough for this `ε`, and for all sufficiently large even tori, `R² X_1` and `R² Y_1` are within `ε` of `C_1`,
and `R²` times the difference of the charge gap and
`U - 4d` is within `ε` of `2 C_1`. -/
theorem theorem_1_3_thermodynamic_first (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U →
      ∀ᶠ L in atTop, ∀ [NeZero L], IsEvenTorusSize L →
        |polaronR d U ^ 2 * torusX d L U 1 - oneHoleConst d.toNat| < ε ∧
        |polaronR d U ^ 2 * torusY d L U 1 - oneHoleConst d.toNat| < ε ∧
        |polaronR d U ^ 2 * (torusE d L U 1 + torusEPlus d L U - 2 * torusE d L U 0 -
            (U - 4 * d.toReal)) - 2 * oneHoleConst d.toNat| < ε := by
  sorry

/-- Two-hole binding at fixed coupling, the remark after Theorem 1.3: for every
`U ≥ U₀` the bounds hold on all sufficiently large even tori. The constants `c` and `C` do not
depend on `U`. The size from which the bounds hold may. -/
theorem theorem_1_3_binding_fixed_coupling (d : Dim) :
    ∃ c C U₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ᶠ L in atTop, ∀ [NeZero L], IsEvenTorusSize L →
        c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ∧
        2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) ∧
        c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ∧
        2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) := by
  sorry

/-- The optimal radius `r_*` of Section 1.4 exists and is unique. -/
theorem section_1_4_optimal_radius (d : Dim) :
    ∃! r : ℝ, 0 < r ∧ dropletEnergy d.toNat r = oneHoleConst d.toNat := by
  sorry

/-- **Theorem 1.3 (pinned droplet)**. Let `r` be the optimal radius, which exists and is unique by
`section_1_4_optimal_radius`, and let the pin strength `lam > 0` be fixed. As `R → ∞` with `L / R → ∞` on even tori
with `L ≥ 4`, the vacancy probability and the expected net deficit of every ground state, pure or mixed, of either
pinned model, multiplied by `R^d` as densities on mesh cells of side `1 / R`, converge to `φ²` in `L¹_loc`,
uniformly in the state. The integrands are bounded and measurable on the cube, so these are finite integrals. The
expectation of the squared total spin of the lattice ball, divided by the square of its number of sites, converges
to `1 / 4`. -/
theorem theorem_1_3_pinned_droplet (d : Dim) (r : ℝ) (hr : 0 < r)
    (hopt : dropletEnergy d.toNat r = oneHoleConst d.toNat) (lam : ℝ) (hlam : 0 < lam) :
    ∃ φ : Space d.toNat → ℝ, IsGroundMode r φ ∧
      ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
        ∀ (m : Model) (L : ℕ) [NeZero L] (U : ℝ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
          IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U → M₀ * polaronR d U ≤ L →
          IsPinnedGroundState d L U m r lam ρ →
          (∫ y in spaceCube d.toNat M,
            |rescaled (polaronR d U) (fun x => stateExpect (vacancyOp x) ρ) y - φ y ^ 2|) < ε ∧
          (∫ y in spaceCube d.toNat M,
            |rescaled (polaronR d U) (fun x => stateExpect (deficitOp {x}) ρ) y - φ y ^ 2|) < ε ∧
          |stateExpect (totalSpinSq (pinRegion d L U r)) ρ / (pinRegion d L U r).card ^ 2 - 1 / 4| < ε := by
  sorry

/-- The exchange density `a = lim A(Λ) / N` of Section 1.1: the limit along even tori exists and is positive. -/
theorem section_1_1_exchange_density (d : Dim) :
    Tendsto (fun n : ℕ => undopedMax (torusGraph d.toNat (2 * n + 4)) /
      ((2 * n + 4 : ℕ) : ℝ) ^ d.toNat) atTop (nhds (exchangeDensity d.toNat)) ∧
      0 < exchangeDensity d.toNat := by
  sorry

/-- For both models and every scaled density `c > 0` there are ground states along a joint limit with a local spin
limit. -/
theorem joint_limits_exist (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) :
    ∃ (S : GroundSequence d m) (ω : LocalFamily d.toNat),
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop ∧
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop ∧
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) ∧
      LocalTendsto S.family ω := by
  sorry

/-- For both models and every scaled density `c > 0` there are iterated limits as in Theorem 1.1. -/
theorem iterated_limits_exist (d : Dim) (m : Model) (c : ℝ) (hc : 0 < c) :
    ∃ (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) ∧
      Tendsto (fun k => polaronR d (U k)) atTop atTop ∧
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) ∧
      LocalTendsto ω ω' := by
  sorry

/-- Both pinned models have ground states on every even torus with `L ≥ 4`. The theorem covers all real `U`, `r` and
`lam`, for the operators that the same formulas give. The physical pin is the case `U > 0`, `r > 0` and `lam > 0`. -/
theorem pinned_ground_state_exists (d : Dim) (m : Model) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L)
    (U r lam : ℝ) : ∃ ρ, IsPinnedGroundState d L U m r lam ρ := by
  sorry

end Theorems

end HubbardCoexistence
