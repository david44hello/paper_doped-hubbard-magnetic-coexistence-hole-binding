# Kernel axiom audit

Lean reported dependencies for 36 distinct declarations in 36 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HubbardCoexistence.hubbard_theory_nonvacuous` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lem_2_1_alt_proj_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lem_2_1_pair_summation_bound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lem_2_1_three_spin_transposition_bound` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lem_3_1_three_cycle_singlet_bound` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_3_2_crossover` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_4_3_sparse` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_5_1_winding` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_4_1_commutator_cs_absorb` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_4_2_reset_defect_bound` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_4_3_sparse_scale_opt` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_5_error_dominance_over_R` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_5_excursion_series_bound` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_5_interval_energy_bound` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_5_winding_exponent_min` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_6_2_ball_energy_unique_min` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_6_3_bessel_2d_binding_strict` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_6_3_binding_criterion_iff` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_6_3_binding_gap_from_bessel` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_6_3_one_hole_tJ_asymptotic` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_6_3_spherical_bessel_3d_binding_strict` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_7_1_projected_eigenvalue_bound` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_7_3_angular_transport_identity` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_8_arccos_cos_lipschitz` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_8_positive_fraction_algebra` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sec_8_prod_cos_sq_bound` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_1_local_coexistence_iterated` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_1_local_coexistence_joint` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_2_crossover_bounds` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_2_uniform_comparison` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_charge_gap_corollary` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_one_hole_asymptotic` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_pinned_total_spin` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_pinned_vacancy_density` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_thermo_first_energy_limits` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_two_hole_binding` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
