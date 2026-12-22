# What to read

This guide explains what the Lean files prove about *Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model* and where to look.

## The short version

1. The three main theorems are in `HubbardCoexistence/Paper/Statements.lean`. They speak about the actual Hubbard and projected t-J Hamiltonians on the fermionic Fock space of the torus $(\mathbb{Z}/L\mathbb{Z})^d$, $d = 2, 3$.
2. No outside result is assumed. The one classical theorem that Mathlib does not contain, the Faber–Krahn inequality, is proved in `Phys/FaberKrahn.lean`.
3. To trust the result you need to read the statements in `Paper/Statements.lean` and the definitions in `Defs/`. Lean checks the rest.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `Defs/` that the main theorems use, and states fifteen theorems with open proofs: the eleven of `Paper/Statements.lean` and four of `Paper/Satisfiable.lean`. It imports Mathlib only. `RegistrySolution.lean` imports the library, which proves the same statements under the same names. The numbered lemmas in `Paper/Lemmas.lean` and the facts in `Paper/WellDefined.lean` are proved in the library and are not compared.

## The definitions

The definitions are together in `Defs/All.lean`, in the order of this table and with the same text as in the challenge. Four that no compared statement uses, among them the Faber–Krahn inequality, are in `Defs/More.lean`. The files named in the table import both. On a finite torus the averaged spin matrices need not have trace one, because a site can be empty or doubly occupied, while the limits in Theorem 1.1 are normalized spin states.

| File | Content | Paper |
| --- | --- | --- |
| `Defs/Model.lean` | Dimension, torus size, $J = 4/U$, $R$, hole density, the excesses $X_h$ and $Y_h$ | 1.1, 1.3 |
| `Defs/Fock.lean` | Fock space, creation and annihilation operators, the two Hamiltonians, ground energies at fixed electron number | 1.1 |
| `Defs/Continuum.lean` | The exchange density $a$, Dirichlet eigenvalues, the one-hole constant $C_1$, the Faber–Krahn inequality | 1.1, 1.4 |
| `Defs/Pinned.lean` | Ground states (pure or mixed), the pin, vacancy and net deficit, total spin, rescaled densities, the ground mode $\phi$ | 1.4 |
| `Defs/SpinStates.lean` | Spin states on $\mathbb{Z}^d$, saturated states, antiferromagnetic energy minimizers, translation-averaged limits | 1.2 |

## The main theorems

| Paper | Lean, in `Paper/Statements.lean` |
| --- | --- |
| Theorem 1.1 | `theorem_1_1_local_coexistence_iterated`, `theorem_1_1_local_coexistence_joint` |
| Theorem 1.2 | `theorem_1_2_uniform_comparison`, `theorem_1_2_crossover_bounds` |
| Theorem 1.3 | `theorem_1_3_one_hole_asymptotic`, `theorem_1_3_two_hole_binding`, `theorem_1_3_charge_gap`, `theorem_1_3_thermodynamic_first`, `theorem_1_3_binding_fixed_coupling`, `theorem_1_3_pinned_droplet` |
| Section 1.4 | `section_1_4_optimal_radius` |

`Paper/Lemmas.lean` restates the numbered lemmas and propositions of Sections 2 to 6. The lemmas of Sections 7 and 8 are steps of the printed proofs and are not restated there. `Paper/Satisfiable.lean` shows that the hypotheses of Theorem 1.1 can be met and that the pinned models have ground states. `Paper/WellDefined.lean` shows that the infima, volumes and integrals in the definitions are genuine in the cases that the main theorems use. `CLAIM_MAP.tsv` lists every formalized claim with its Lean name.

## What is not formalized

- **The explicit lower bound (1.1) for the binding energy.** `theorem_1_3_two_hole_binding` proves the bounds with a positive constant $c_d$ and does not give its value.
- **Corollary 5.2**, that two holes repel on small tori.
- **Half filling at small $U$.** The paper proves it for every $U > 0$, the Lean library for large $U$.
- **Numerical values** of constants such as $C_1$, and the remarks in Sections 1.6 and 9.

No main theorem needs any of these. Lemma 6.1 and the stability part of Proposition 6.2 are proved in restricted forms, described in the last section.

## How the proofs are organized

Most proofs are in `Phys/`. The existence proofs for ground states and limits are in `Paper/Satisfiable.lean`, and `Paper/` has some short deductions. The proofs in `Phys/` work with real matrices on occupation configurations. `Phys/Bridge` proves that on the even tori their lowest values are the ground energies of the operators in `Defs/All.lean`.

| Paper | Files in `Phys/` |
| --- | --- |
| Section 2, exclusion | `Exclusion` |
| Section 3, exchange cost of mobility | `Plaquette`, `Crossover`, `CubeTrial` |
| Section 4, rotation and localization | `Rotation`, `Compare`, `Reset`, `Tensor`, `Localize` |
| Section 5, charge sectors | `WindingBase`, `WindingHierarchy`, `Winding` |
| Theorem 1.2 | `TheoremTwo` |
| Section 6, one-hole energy | `ExchangeDensity`, `Measurement`, `FreeDomain`, `OneHoleBox`, `BallModes`, `BallTrial`, `BindingGap`, `TorusBox`, `FaberKrahn`, `TheoremThree` |
| Section 7, pinned droplet | `GroundMode`, `DropletKinetic`, `DropletState`, `PinnedLocal`, `PinnedHubbard`, `DropletFinal` |
| Section 8, local coexistence | `LocalGauge`, `HubLocal`, `MixedStates`, `PhaseMeasure`, `PhaseCutoff`, `PhaseVolume`, `PhaseCells`, `PhaseSplit`, `PhaseLimit`, `LocalStates`, `TheoremOne` |

## The proofs in outline

1. **Comparison of the models (Theorem 1.2).** A rotation removes, to leading order, the hops that create doubly occupied sites (`Rotation`). The Hubbard energy is compared with the energy of an operator with tagged vacancies (`Winding`), and that energy with the projected t-J model (`Compare`, `Localize`). The crossover bounds are proved for the projected model (`Crossover`) and carried over.
2. **What mobility costs.** On a plaquette a hole can reach the opposite corner in two ways. If its kinetic energy is low, the spins around it have little singlet weight, so it costs exchange energy (`Plaquette`). A similar argument limits the number of holes in a box at low kinetic energy (`Exclusion`).
3. **One and two holes (Theorem 1.3).** A measurement of the local exchange turns one hole into a particle in a domain that costs exchange energy in proportion to its volume (`Measurement`, `OneHoleBox`). By the Faber–Krahn inequality the ball is the best domain (`FaberKrahn`, `FreeDomain`). Trial states give the matching upper bound, and two holes in a suitable common ball have less energy than two separate ones (`BallTrial`, `BindingGap`). The stability of the optimal ball gives the pinned droplet (`DropletState`, `DropletFinal`).
4. **Many holes (Theorem 1.1).** At small positive scaled density a measurement and a cutoff divide the torus into cells with few singlets and cells with nearly the maximal singlet density, both in total over the cells (`PhaseCutoff`, `PhaseCells`, `PhaseSplit`). In the limit they give the saturated and the antiferromagnetic part (`PhaseLimit`, `TheoremOne`).

## Where the Lean proof differs from the paper

1. **Section 8.** The paper passes to random limit fields. The Lean proof makes its estimates at finite volume and takes the limit at the end. It removes vacancies where their measured amplitude is small, with a cutoff that is linear in the logarithm of the amplitude, and gets explicit error bounds.
2. **Proposition 5.1.** The paper proves it in Appendix A by an expansion in defect curves. The Lean proof lifts a ground vector to configurations with marks and estimates it with a weighted chain inequality.
3. **Half filling.** The paper proves for every $U > 0$, with the reflection method of Lieb, that the lowest energy over all electron numbers is attained at half filling. The Lean proof covers large $U$, which is the case that is used, and deduces it from Lemma 4.2 and Proposition 5.1.
4. **Section 7.** An exact lattice identity with a positive function close to the ground mode replaces the strong convergence of gradients.
5. **Lemma 6.1.** The Lean lemmas are stated for pure states, in the open cube with real amplitudes. The measurement has finitely many outcomes. On the torus the mean absolute reading error is bounded. The paper bounds the error of every single reading, with constant 1 where Lean has a constant that depends on the dimension. In the open cube the Lean lemma treats one vacancy, which is the case that is used, and compares only the weighted mean of the readings with the exchange in the cell, so errors of opposite sign can cancel. It also bounds the mean excess of the readings over the exchange density, and it has no statement about local spin matrices. Of (6.1) it has the bound for the lattice energy of the vacancy amplitudes. It says nothing about the kinetic energy of the states after the measurement, which the paper and the torus lemma bound too. The paper allows any number of vacancies in the cube. In both cases the width of the measurement is at most 1, and the width term in (6.2) has a constant that depends on the dimension.
6. **Proposition 6.2, stability.** The Lean theorem treats cubes that are centred at the centre of the ball. The paper allows every cube that contains the ball with positive clearance. For centred cubes no clearance is needed. The pinned droplet uses a centred cube.
7. **Faber–Krahn inequality.** The paper cites it. The Lean proof derives a Brunn–Minkowski bound from the Prékopa–Leindler inequality, compares a function with its rearrangement through a sup-convolution, and uses Rademacher's theorem from Mathlib.

None of these changes a statement of the main theorems.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
