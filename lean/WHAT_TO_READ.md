# What to Read: Guide to the Lean 4 Formalization

This guide explains the structure, proved claims, explicit hypotheses, prior-work attribution, and independent verification of the Lean 4 formalization for *Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model*. For detailed scope notes on each input structure, see [AUDIT_NOTES.md](AUDIT_NOTES.md).

## Overview and attribution

The paper analyzes the strong-coupling, low-doping regime of the repulsive Hubbard model and projected $t$–$J$ model ($t = 1$, $J = 4/U$, $R = J^{-1/(d+2)}$) on even square and simple cubic tori $\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$ ($d \in \{2, 3\}$, even $L \ge 4$). It establishes:
1. Local phase coexistence in translation-averaged local spin limits (a mixture of a saturated ferromagnet and an undoped Heisenberg antiferromagnetic energy minimizer, with ferromagnetic fraction bounded above and below by positive constants times the scaled density $c$), in both the thermodynamic-limit-first iterated regime and the joint limit $L/R \to \infty$, $\delta R^d \to c$.
2. A uniform per-hole energy comparison $|X_h - Y_h| \le C_d h U^{-2/(d+1)}$ valid for all $1 \le h \le N$ with no system-size restriction, together with matching crossover energy bounds through $\max\{R^{-2}, \delta^{2/d}\}$ for $L \ge C'_d R$.
3. The sharp one-hole energy asymptotic $R^2 X_1, R^2 Y_1 \to C_1$ from a continuum ball variational principle, the Hubbard charge gap corollary via particle–hole symmetry, unpinned two-hole ground-energy binding bounds in both models, and under a weak spin-independent pin on the optimal ball $D$, $L^1_{\mathrm{loc}}$ convergence of both rescaled vacancy probability and net deficit to $\phi^2$ alongside asymptotically maximal total spin $|D|^{-2}\langle(\sum_{i \in D}\mathbf{S}_i)^2\rangle \to 1/4$.

Prior work is cited explicitly and kept distinct from this paper's deductions:
- **T. Grover (`arXiv:2612.19847v1`):** Eq. (2) supplies the half-filled charge reference $G = E_0$ at $U > 4(1 + \sqrt{2})d$ (`GroverInputs`). Eqs. (4)–(7) supply the defect-curve conventions used in Section 5; the many-vacancy coherent-propagation partition bound in `WindingExpansionInputs` is this paper's own construction.
- **Context references:** Nagaoka (1966), White–Affleck, Eisenberg–Berkovits–Huse–Altshuler, Maśka et al., Mishra–Senthilkumar (`arXiv:2612.23527v2`), and Goel (2026) provide physical context and half-filling background only; none enters as a formal dependency.

## File layout

- `HubbardCoexistence/Defs/Model.lean` — Dimensions `Dim`, models `Model`, torus size and density definitions, couplings `exchangeJ`, `polaronR`, excess energies `excessX`, `excessY`, `shiftB`, continuum ball objective `ballEnergy`, `optimalRadius`, `optimalEnergy`, `SpinStateTheory` (modeling both finite-torus local states that may carry defects and defect-free limiting spin-$1/2$ states on $\mathbb{Z}^d$, with convex `eval_mix` and nearest-neighbour zero-singlet saturation criterion), `HubbardTheory`, and iterated/joint limit predicates.
- `HubbardCoexistence/Defs/SpinCore.lean` — Concrete three-spin-$1/2$ state space $(\mathbb{C}^2)^{\otimes 3}$ (`ThreeSpin`, `sqNorm3`, transpositions `swap12`, `swap13`, `swap23`, 3-cycle `cycle3`, singlet projector `singletProj12`, alternating projector `altProj3`) and exact `tsum` Bessel functions `besselJ` and 3D spherical Bessel numerator `sphericalBesselFn`.
- `HubbardCoexistence/Defs/Inputs.lean` — Seven explicitly named hypothesis bundles (`GroverInputs`, `KineticExclusionInputs`, `LocalRotationInputs`, `WindingExpansionInputs`, `ContinuumBallInputs`, `PinnedDropletInputs`, `LocalPhaseInputs`) collected in `PaperInputs`. Zero custom axioms appear anywhere in the repository.
- `HubbardCoexistence/Paper/Statements.lean` — All 36 mapped declarations, delegating via private imports to `Proofs/`.
- `HubbardCoexistence/Proofs/` — Complete proofs across 8 modules: `SpinAlgebra.lean`, `BesselBinding.lean`, `PhaseCore.lean`, `AnalyticCores.lean`, `MainTransfer.lean`, `MainDropletPin.lean`, `MainPhase.lean`, and `ModelWitness.lean`.
- `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `PrintAxioms.lean` — Machine-checked claim map (36 mapped declarations plus 6 explicitly marked unformalized operator/functional-analytic lemmas), 36-target axiom audit, scope notes, and 10-headline `#print axioms` quick check.
- `../comparator/` — Independent `Challenge.lean` specification and `comparator.json` checking all 36 declarations against Lean's three standard kernel axioms.

## What Lean proves

### 1. Main theorems and supporting deductions (15 declarations, `PROVED GIVEN` explicit named inputs)

All 15 paper-level declarations use only Lean's three standard kernel axioms together with the explicit hypothesis bundles in `Defs/Inputs.lean` (no Section 1 theorem is assumed; see [AUDIT_NOTES.md](AUDIT_NOTES.md)):

- **Theorem 1.1 (local coexistence):**
  - `theorem_1_1_local_coexistence_joint`: joint limit $R \to \infty$, $L/R \to \infty$, $\delta R^d \to c \in (0, c_0(d))$ for both Hubbard and projected $t$–$J$, deriving saturation, antiferromagnetic energy minimization, literal mixture equality across all finite windows via `eval_ext`, and $c_d c \le p \le C_d c < 1$.
  - `theorem_1_1_local_coexistence_iterated`: thermodynamic-limit-first iterated limit, proved directly from the joint-limit theorem by explicit diagonal selection over the countable basis of finite local spin windows.
- **Theorem 1.2 (uniform comparison and crossover):**
  - `theorem_1_2_uniform_comparison`: $|X_h - Y_h| \le C_d h U^{-2/(d+1)}$ uniformly in $L$ and $1 \le h \le N$ (no $L/R$ size restriction), deduced from Propositions 4.3 and 5.1 and Grover Eq. (2).
  - `theorem_1_2_crossover_bounds`: matching lower and upper bounds in $\max\{R^{-2}, \delta^{2/d}\}$ for both $X_h$ and $Y_h$ when $L \ge C'_d R$, deduced from Proposition 3.2, uniform comparison, and unconditional error dominance $U^{-2/(d+1)} = o(R^{-2})$.
- **Theorem 1.3 (one-hole asymptotic, binding, charge gap, and pinned droplet):**
  - `theorem_1_3_one_hole_asymptotic`: $R^2 X_1, R^2 Y_1 \to C_1$ as $R \to \infty$ with $L/R \to \infty$.
  - `theorem_1_3_two_hole_binding`: unpinned ground-energy binding bounds for both $2E_1 - E_2 - E_0$ and $2F_1 - F_2 - F_0$, deduced from the one-hole asymptotic, two-hole polarized-ball upper trial, crossover nonnegativity, and the conditional strict gap $C_2 < 2 C_1$.
  - `theorem_1_3_charge_gap_corollary`: $E_1 + E_{-1} - 2E_0 = U - 4d + 2C_1 R^{-2} + o(R^{-2})$ via bipartite particle–hole symmetry.
  - `theorem_1_3_thermo_first_energy_limits`: thermodynamic-limit-first one-hole asymptotics and unpinned binding for every sufficiently large finite $U$ on all sufficiently large even tori $L \ge L_0(U)$.
  - `theorem_1_3_pinned_vacancy_density`: $L^1_{\mathrm{loc}}$ convergence to $\phi^2$ of both rescaled vacancy probability and expected net deficit for every pinned ground state of either model, deduced from projected box stability and vanishing defect transfer error.
  - `theorem_1_3_pinned_total_spin`: $|D|^{-2}\langle(\sum_{i \in D}\mathbf{S}_i)^2\rangle \to 1/4$ for every pinned ground state of either model, deduced from projected $O(R^{-d})$ spin–singlet decomposition, pair-singlet vanishing, and vanishing physical transfer at fixed $\lambda > 0$.
- **Supporting deductions:** `prop_3_2_crossover` (optimizing the polarized-cube trial side length $s = \max(1, \lfloor\min(R, \delta^{-1/d}/3)\rfloor)$ and combining exclusion + dimer–plaquette lower bounds), `prop_4_3_sparse` (optimizing $\ell = \lceil U^{1/(d+1)} \rceil$), `prop_5_1_winding` (partition-function exponent minimization from Eq. (4.5)), `sec_6_3_binding_gap_from_bessel` (conditional $C_2 < 2 C_1$ from unit-ball spectral inputs + unconditional scalar Bessel bounds), and `sec_6_3_one_hole_tJ_asymptotic`.

### 2. Unconditional concrete mathematical cores and consistency witness (21 declarations, `PROVED` from Mathlib alone)

- **Spin-$1/2$ three-particle algebra (`Proofs/SpinAlgebra.lean`):** `lem_2_1_alt_proj_zero` ($P_{\mathrm{alt}} = 0$ on $(\mathbb{C}^2)^{\otimes 3}$), `lem_2_1_three_spin_transposition_bound` ($2\|v\|^2 \le \|(I+T_{12})v\|^2 + \|(I+T_{13})v\|^2$), `lem_2_1_pair_summation_bound`, `lem_3_1_three_cycle_singlet_bound` ($3\|P_{12}v\|^2 \le \|(I - V)v\|^2$), and `sec_7_3_angular_transport_identity`.
- **Continuum ball optimization and exact Bessel / spherical-Bessel binding certificates (`Proofs/BesselBinding.lean`):** `sec_6_2_ball_energy_unique_min`, `sec_6_3_binding_criterion_iff`, `sec_6_3_bessel_2d_binding_strict` (proving $J_0' = -J_1$, $J_1 > 0$ on $(0, 2.40]$, $J_0 > 0$ on $[0, 2.40]$, $J_1(3.84) < 0$, IVT root in $(2.40, 3.84)$, and $1 + (j_{1,1}/j_{0,1})^2 < 4$), and `sec_6_3_spherical_bessel_3d_binding_strict` (proving $\sin\pi - \pi\cos\pi > 0$, $\sin(4.50) - 4.50\cos(4.50) < 0$, IVT root in $(\pi, 4.50)$, and $1 + (k_{1,1}/\pi)^2 < 2^{5/3}$).
- **Sections 4, 5, 7, 8 analytic inequalities (`Proofs/AnalyticCores.lean`, `Proofs/PhaseCore.lean`):** `sec_4_1_commutator_cs_absorb`, `sec_4_2_reset_defect_bound`, `sec_4_3_sparse_scale_opt`, `sec_5_interval_energy_bound`, `sec_5_excursion_series_bound`, `sec_5_winding_exponent_min`, `sec_5_error_dominance_over_R`, `sec_7_1_projected_eigenvalue_bound`, `sec_8_arccos_cos_lipschitz`, `sec_8_prod_cos_sq_bound`, and `sec_8_positive_fraction_algebra`.
- **Hypothesis-record consistency (`Proofs/ModelWitness.lean`):** `hubbard_theory_nonvacuous` exhibits concrete data with inhabited `GroundState` and `PinnedGroundState` families satisfying all fields of `PaperInputs` for $d \in \{2, 3\}$.

## Verification summary

All code and comparator verification ran on Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with pinned Mathlib `56a005855e`. Every `.lean` source file and every `comparator/` file is byte-identical between the verified code commit and this release.

- **Clean build and audit:** `./scripts/check.sh` on a fresh checkout from empty passed in `50.30s` (peak RSS `2.86 GB`, well below 5 GB) with empty `git status`, `36/36` standard-only `#print axioms` reports (`propext`, `Classical.choice`, `Quot.sound`, `0` error lines), passing `./scripts/check.sh --test`, and passing `lake env lean PrintAxioms.lean` (`10` headline declarations, `3.48s`, peak RSS `1.44 GB`).
- **Native module replay (13 library modules: 1 empty root module `HubbardCoexistence` + 12 non-empty leaf modules, each with matching `.olean`, `.olean.server`, and `.olean.private` split artifacts):**
  - Native `leanchecker` (`sha256: 12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6`): **12/12 leaf modules passed** (`93.53s`, peak RSS `2.50 GB`).
  - Separate native `leanchecker-paranoid` (`sha256: ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274`): **12/12 leaf modules passed** (`97.81s`, peak RSS `2.41 GB`).
- **Split-file declaration inventory and all-module export (7 checker runs across 6 distinct implementations; bundled and standalone NanoDa are two versions of one implementation):**
  - Split-file `.olean`, `.olean.server`, and `.olean.private` inventory enumerated `595` safe constant entries representing `593` distinct safe constant names across all `13` modules (`0` skipped `unsafe`/`partial` helpers, `0` missing).
  - Single all-module export via `leanexport` (`f6a6483d`, `31,105` declaration records, `593/593` safe constants present, `missing = 0`, SHA-256 `dbd3544a0b46790cae7dd708a08ec7c64f48cf04c99bc6d055c70a35d5d6c5b8`) passed all seven checker runs:
    1. `leanchecker --from-export` (`12c38901`) — accepted (`42.26s`, `456 MB` RSS)
    2. `leanchecker-paranoid --from-export` (`ca74d1e9`) — accepted (`53.37s`, `421 MB` RSS)
    3. `lean4lean --import` (`baaec030`) — `31,102` declarations checked (`46.69s`, `375 MB` RSS)
    4. bundled `nanoda_bin` (`cbf13950`) — `32,715` declarations checked with zero typechecking errors and one non-fatal axiom-printer diagnostic (`21.30s`, `235 MB` RSS)
    5. standalone `nanoda 0.4.32` (`9b5b5be4`) — `32,715` declarations checked with zero typechecking errors and one non-fatal axiom-printer diagnostic (`21.51s`, `228 MB` RSS)
    6. `con-leche --verified --jobs=1` (`23a32522`) — `31,105` declarations accepted (`33.28s`, `342 MB` RSS)
    7. `con-ron --verified --jobs=1` (`60f4ca9f`) — `31,105` declarations accepted (`16.35s`, `443 MB` RSS)
- **Lake Comparator (all 36 targeted declarations and their `30,862` transitive solution records / `30,859` `lean4lean` declarations, distinct from the `31,105`-record all-module export):**
  - Standard `lake comparator` (`2` kernel invocations on solution: bundled `nanoda_bin` + Lean default kernel): **passed** (`Your solution is okay!`, `133.41s`, `501 MB` RSS).
  - `lake comparator --paranoid` (`7` kernel invocations on solution: bundled `nanoda_bin` twice, `leanchecker-paranoid --from-export`, `lean4lean` checking `30,859` declarations, `con-leche --verified` accepting `30,862` declarations, `con-ron --verified` accepting `30,862` declarations, and Lean default kernel): **passed** (`Your solution is okay!`, `211.71s`, `501 MB` RSS).
  - Standalone `nanoda 0.4.32` (`9b5b5be4`, configured via `external_kernels.nanoda` with `enable_nanoda: false`, `2` kernel invocations on solution: standalone `nanoda 0.4.32` + Lean default kernel): **passed** (`Your solution is okay!`, `87.73s`, `503 MB` RSS).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
