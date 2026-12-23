# Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model

Lean 4 formalization of the main theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25442552](https://doi.org/10.5281/zenodo.25442552)).

The Hubbard model describes electrons that hop on a lattice and repel each other on the same site. The theorems concern its ground states on the square and the simple cubic lattice at strong repulsion $`U`$, close to one electron per site. All statements are about the actual Hamiltonians on the fermionic Fock space of the torus $`(\mathbb{Z}/L\mathbb{Z})^d`$, $`d = 2, 3`$. No outside result is assumed.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and fifteen theorems. It imports Mathlib only. The library in `lean/HubbardCoexistence/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Notation: $`N = L^d`$ with $`L \ge 4`$ even, $`J = 4/U`$, $`R = J^{-1/(d+2)}`$. $`E_h`$ and $`F_h`$ are the ground energies of the Hubbard and the projected t-J Hamiltonian with $`N - h`$ electrons. $`X_h = E_h - E_0 - h(U/2 - 2d)`$ and $`Y_h = F_h - F_0 + 2dh`$. The constants depend on $`d`$ only.

1. **Coexistence of two magnetic phases** (Theorem 1.1): `theorem_1_1_local_coexistence_iterated`, `theorem_1_1_local_coexistence_joint`. Let $`R \to \infty`$, and let the hole density $`\delta > 0`$ satisfy $`\delta R^d \to c`$ with $`0 < c < c_0(d)`$. Then every translation-averaged local spin limit of ground states, pure or mixed, is a mixture $`p\,\omega_{\mathrm{sat}} + (1-p)\,\omega_{\mathrm{AF}}`$ of a saturated state and an antiferromagnetic energy minimizer, with $`c_d c \le p \le C_d c < 1`$. This holds for both Hamiltonians, with the thermodynamic limit first and along joint limits with $`L/R \to \infty`$.
2. **Doping energies** (Theorem 1.2): `theorem_1_2_uniform_comparison`, `theorem_1_2_crossover_bounds`. For $`U \ge U_0(d)`$ and $`1 \le h \le N`$, $`|X_h - Y_h| \le C h U^{-2/(d+1)}`$. If also $`L \ge C' R`$, both $`X_h/h`$ and $`Y_h/h`$ lie between constant multiples of $`\max(R^{-2}, (h/N)^{2/d})`$.
3. **One hole and binding of two holes** (Theorem 1.3): `theorem_1_3_one_hole_asymptotic`, `theorem_1_3_two_hole_binding`, `theorem_1_3_charge_gap`, `theorem_1_3_thermodynamic_first`, `theorem_1_3_binding_fixed_coupling`. As $`R \to \infty`$ and $`L/R \to \infty`$, $`R^2 X_1`$ and $`R^2 Y_1`$ converge to an explicit variational constant $`C_1`$, the charge gap is $`U - 4d + 2 C_1 R^{-2} + o(R^{-2})`$, and $`2E_1 - E_2 - E_0`$ and $`2F_1 - F_2 - F_0`$ lie between positive multiples of $`R^{-2}`$.
4. **The pinned droplet** (Theorem 1.3): `theorem_1_3_pinned_droplet`. With a weak attractive potential for the hole on the optimal ball, the rescaled vacancy density and net deficit of every one-hole ground state converge in $`L^1_{\mathrm{loc}}`$ to the square of the first Dirichlet eigenfunction of the ball as $`R \to \infty`$ and $`L/R \to \infty`$, and the total spin of the ball is asymptotically maximal.
5. **Supporting facts:** `section_1_1_exchange_density` (the exchange density exists and is positive), `section_1_4_optimal_radius` (the optimal radius exists and is unique), `joint_limits_exist`, `iterated_limits_exist` and `pinned_ground_state_exists` (the states in Theorems 1.1 and 1.3 exist).

The theorems compare energies of different electron numbers. They do not claim superconductivity, and they do not describe the shapes of the domains.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
