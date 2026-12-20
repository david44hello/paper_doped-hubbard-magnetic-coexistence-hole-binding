-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

noncomputable section

namespace HubbardCoexistence

open scoped BigOperators

/-! ### Concrete three-spin-1/2 state space `(ℂ^2)^{⊗ 3}` (Sections 2, 3, 7) -/

/-- Explicit state vector on three spin-`1/2` sites `(ℂ^2)^{⊗ 3}`. -/
abbrev ThreeSpin := Fin 2 × Fin 2 × Fin 2 → ℂ

/-- Squared Euclidean norm `‖v‖^2 = ∑_{s ∈ {0,1}^3} |v(s)|^2`. -/
def sqNorm3 (v : ThreeSpin) : ℝ :=
  ∑ s : Fin 2 × Fin 2 × Fin 2, Complex.normSq (v s)

/-- Transposition `T_{12}` swapping spins 1 and 2 (`T_{ow}` in Lemma 2.1). -/
def swap12 (v : ThreeSpin) : ThreeSpin :=
  fun s => v (s.2.1, s.1, s.2.2)

/-- Transposition `T_{13}` swapping spins 1 and 3 (`T_{ow'}` in Lemma 2.1). -/
def swap13 (v : ThreeSpin) : ThreeSpin :=
  fun s => v (s.2.2, s.2.1, s.1)

/-- Transposition `T_{23}` swapping spins 2 and 3 (`T_{ww'}` in Lemma 2.1). -/
def swap23 (v : ThreeSpin) : ThreeSpin :=
  fun s => v (s.1, s.2.2, s.2.1)

/-- Cyclic 3-permutation `V` cycling spins `(1, 2, 3) ↦ (2, 3, 1)` (Lemma 3.1, Section 7.3). -/
def cycle3 (v : ThreeSpin) : ThreeSpin :=
  fun s => v (s.2.1, s.2.2, s.1)

/-- Singlet projection `P_{12} = (I - T_{12}) / 2` on the first two spin-`1/2` sites. -/
def singletProj12 (v : ThreeSpin) : ThreeSpin :=
  fun s => ((1 : ℂ) / 2) * (v s - swap12 v s)

/-- Alternating projection `P_alt` on three spin-`1/2` sites. -/
def altProj3 (v : ThreeSpin) : ThreeSpin :=
  fun s =>
    ((1 : ℂ) / 6) *
      (v s + cycle3 v s + cycle3 (cycle3 v) s - swap12 v s - swap13 v s - swap23 v s)

/-! ### Concrete Bessel and spherical Bessel functions for two-hole binding (Section 6.3) -/

/-- `m`-th term `(-1)^m (x/2)^{2m+ν} / (m! (m+ν)!)` of the Bessel series `J_ν(x)`. -/
def besselTerm (ν m : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ m) * (x / 2) ^ (2 * m + ν) /
    ((Nat.factorial m : ℝ) * (Nat.factorial (m + ν) : ℝ))

/-- Bessel function of the first kind `J_ν(x) = ∑_{m=0}^∞ (-1)^m (x/2)^{2m+ν} / (m! (m+ν)!)`. -/
noncomputable def besselJ (ν : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, besselTerm ν m x

/-- Spherical Bessel numerator `sin x - x cos x` whose first positive root above `π` gives the
3D angular Dirichlet mode `λ_2(B_1)` (Section 6.3). -/
noncomputable def sphericalBesselFn (x : ℝ) : ℝ :=
  Real.sin x - x * Real.cos x

end HubbardCoexistence
