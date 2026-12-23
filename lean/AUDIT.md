# Kernel axiom audit

Lean reported dependencies for 37 distinct declarations in 37 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HubbardCoexistence.ball_volume_and_mode_finite` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.dirichletEig_genuine` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.faberKrahn_sets_nonempty` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.groundEnergy_isLeast` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.iterated_limits_exist` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.joint_limits_exist` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_2_1_exclusion` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_3_1_open_set` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_3_1_plaquette` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_4_1_density` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_4_1_ground_states` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_4_2_adjacent` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_6_1_measurement` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.lemma_6_1_open_cube` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.oneHoleConst_isLeast` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.pinned_ground_state_exists` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.pinned_integrand_integrable` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_3_2_crossover` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_4_3_sparse` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_5_1_charge_sector` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_6_2_lower` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.prop_6_2_stability` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.section_1_1_exchange_density` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.section_1_4_optimal_radius` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.section_6_2_faber_krahn` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.sectors_nonzero` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.test_integrable` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_1_local_coexistence_iterated` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_1_local_coexistence_joint` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_2_crossover_bounds` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_2_uniform_comparison` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_binding_fixed_coupling` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_charge_gap` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_one_hole_asymptotic` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_pinned_droplet` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_thermodynamic_first` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HubbardCoexistence.theorem_1_3_two_hole_binding` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
