-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.SpinStates
import HubbardCoexistence.Phys.FreeDomain.Eig
import HubbardCoexistence.Phys.OptimalRadius
import HubbardCoexistence.Phys.DropletKinetic
import Mathlib

/-!
# The values in the definitions are genuine

Lean gives a value to every infimum, limit and integral, also when it does not exist. The statements below show
that the infima, volumes and integrals in `Defs/` are genuine in the cases that the main theorems use. The one
limit in `Defs/`, the exchange density, is treated by `section_1_1_exchange_density` in `Paper/Satisfiable.lean`,
and the integrals of the pinned droplet by `pinned_integrand_integrable` there. The statements are not in the paper.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

open MeasureTheory
open scoped InnerProductSpace

/-- The basis vector of one occupation set is a nonzero vector. -/
private lemma single_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S₀ : Finset ι) :
    (EuclideanSpace.single S₀ 1 : Fock ι) ≠ 0 := by
  intro h
  have := congrArg (fun ψ : Fock ι => ψ S₀) h
  simp at this

/-- The basis vector of `S₀` vanishes at every other occupation set. -/
private lemma single_apply_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {S S₀ : Finset ι} (h : S ≠ S₀) :
    (EuclideanSpace.single S₀ 1 : Fock ι) S = 0 := by
  simp [h]

/-- `groundEnergy A K` is a minimum: on a nonzero subspace it is attained by a unit vector, and no unit vector has
a lower expectation. -/
theorem groundEnergy_isLeast {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Module.End ℂ (Fock ι))
    (K : Submodule ℂ (Fock ι)) (hK : ∃ χ ∈ K, χ ≠ 0) :
    IsLeast {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} (groundEnergy A K) := by
  have hcont : Continuous fun ψ : Fock ι => (⟪ψ, A ψ⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_id.inner A.continuous_of_finiteDimensional)
  have hcomp : IsCompact (Metric.sphere (0 : Fock ι) 1 ∩ K) :=
    (isCompact_sphere _ _).inter_right K.closed_of_finiteDimensional
  have hne : (Metric.sphere (0 : Fock ι) 1 ∩ K).Nonempty := by
    obtain ⟨χ, hχ, h0⟩ := hK
    refine ⟨((‖χ‖⁻¹ : ℝ) : ℂ) • χ, ?_, K.smul_mem _ hχ⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  obtain ⟨ψ, ⟨h1, h2⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hleast : IsLeast {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}
      (⟪ψ, A ψ⟫_ℂ).re := by
    refine ⟨⟨ψ, h2, mem_sphere_zero_iff_norm.mp h1, rfl⟩, ?_⟩
    rintro r ⟨χ, hχ, hχ1, rfl⟩
    exact hmin ⟨mem_sphere_zero_iff_norm.mpr hχ1, hχ⟩
  have heq : groundEnergy A K = (⟪ψ, A ψ⟫_ℂ).re := hleast.csInf_eq
  rwa [heq]

/-- For `n ≤ |V|` the projected sector with `n` electrons and the full sector with `|V| + n` electrons are nonzero. The
main theorems use these sectors. -/
theorem sectors_nonzero {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (hn : n ≤ Fintype.card V) :
    (∃ χ ∈ projectedSpace V ⊓ electronSector (V × Fin 2) n, χ ≠ 0) ∧
      ∃ χ ∈ electronSector (V × Fin 2) (Fintype.card V + n), χ ≠ 0 := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := n)
    (by simpa using hn)
  constructor
  · -- one electron of spin `0` on each site of `T`
    have hdouble : NoDouble (T ×ˢ ({0} : Finset (Fin 2))) := fun x hx =>
      absurd (Finset.mem_product.mp hx.2).2 (by simp)
    have hcard : (T ×ˢ ({0} : Finset (Fin 2))).card = n := by simp [hT]
    exact ⟨EuclideanSpace.single (T ×ˢ {0}) 1,
      ⟨fun S hS => single_apply_of_ne fun h => hS (h ▸ hdouble),
        fun S hS => single_apply_of_ne fun h => hS (h ▸ hcard)⟩, single_ne_zero _⟩
  · -- one electron of spin `0` on every site and one of spin `1` on each site of `T`
    have hdisj : Disjoint ((Finset.univ : Finset V) ×ˢ ({0} : Finset (Fin 2))) (T ×ˢ {1}) :=
      Finset.disjoint_product.mpr (Or.inr (by simp))
    have hcard : ((Finset.univ : Finset V) ×ˢ ({0} : Finset (Fin 2)) ∪ T ×ˢ {1}).card =
        Fintype.card V + n := by
      rw [Finset.card_union_of_disjoint hdisj]
      simp [hT]
    exact ⟨EuclideanSpace.single (Finset.univ ×ˢ {0} ∪ T ×ˢ {1}) 1,
      fun S hS => single_apply_of_ne fun h => hS (h ▸ hcard), single_ne_zero _⟩

/-- For smooth functions with compact support the Dirichlet energy and the mass are finite integrals. -/
theorem test_integrable {d : ℕ} {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) ∧ Integrable fun x => u x ^ 2 :=
  ⟨Phys.FreeDomain.integrable_energy hu.1 hu.2.1, Phys.FreeDomain.integrable_sq hu.1 hu.2.1⟩

/-- Every nonempty open set carries a nonzero test function. -/
private lemma exists_test_ne_zero {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : Space d → ℝ, IsTest Ω u ∧ u ≠ 0 := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ c hc
  let f : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, ?_⟩, fun h => ?_⟩
  · rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  · have h1 : f c = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    rw [h] at h1
    simp at h1

set_option linter.unusedVariables false in
/-- For every nonempty open set the infimum that defines the first Dirichlet eigenvalue is taken over a nonempty
set that is bounded below by zero. In particular this holds for all sets in `FaberKrahn`. -/
theorem dirichletEig_genuine {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    let S := {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = 1 ∧
      (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}
    S.Nonempty ∧ ∀ μ ∈ S, 0 ≤ μ := by
  intro S
  constructor
  · obtain ⟨u, hu, h0⟩ := exists_test_ne_zero hΩ hne
    have hm := Phys.FreeDomain.l2Mass_pos hu h0
    refine ⟨dirichletEnergy u / l2Mass u, Submodule.span ℝ {u}, finrank_span_singleton h0,
      Phys.FreeDomain.isTest_span (by simpa using hu), fun w hw => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Phys.FreeDomain.dirichletEnergy_smul c (Phys.FreeDomain.test_diff hu.1),
      Phys.FreeDomain.l2Mass_smul]
    refine le_of_eq ?_
    field_simp
  · exact Phys.FreeDomain.eigSet_lower le_rfl fun u _ => by
      simpa using Phys.FreeDomain.dirichletEnergy_nonneg u

set_option linter.unusedVariables false in
/-- The sets in the Faber--Krahn inequality are nonempty. -/
theorem faberKrahn_sets_nonempty {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Space d)} {r : ℝ} (hr : 0 < r)
    (hv : volume (Metric.ball (0 : Space d) r) = volume Ω) : Ω.Nonempty :=
  nonempty_of_measure_ne_zero (hv ▸ (Metric.measure_ball_pos volume (0 : Space d) hr).ne')

/-- The one-hole constant `C_1` is a minimum over all positive radii. -/
theorem oneHoleConst_isLeast (d : Dim) :
    IsLeast (dropletEnergy d.toNat '' Set.Ioi 0) (oneHoleConst d.toNat) := by
  have hd : 1 ≤ d.toNat := by cases d <;> simp [Dim.toNat]
  obtain ⟨r, ⟨hr, hopt⟩, -⟩ := Phys.optimal_radius d.toNat hd
  refine ⟨⟨r, hr, hopt⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact Phys.DropletKinetic.oneHoleConst_le hd ht

/-- The volume of a ball is finite and the square of a ground mode is integrable. -/
theorem ball_volume_and_mode_finite {d : ℕ} (r : ℝ) :
    volume (Metric.ball (0 : Space d) r) < ⊤ ∧
      ∀ φ : Space d → ℝ, IsGroundMode r φ → Integrable fun x => φ x ^ 2 := by
  refine ⟨measure_ball_lt_top, fun φ hφ => ?_⟩
  by_contra h
  have h1 := hφ.2.2.2.2.2
  rw [integral_undef h] at h1
  exact zero_ne_one h1

end HubbardCoexistence
