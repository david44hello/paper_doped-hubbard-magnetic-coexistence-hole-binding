# Notes on scope

## No outside input

No theorem in `Paper/` has an outside result as a hypothesis. The Faber–Krahn inequality (G. Faber 1923, E. Krahn 1925 and 1926) says that among bounded open sets of $\mathbb{R}^d$ with the same volume, the ball has the smallest first Dirichlet eigenvalue. It is not in Mathlib. It is stated as `FaberKrahn d` in `Defs/More.lean` and proved in `Phys/FaberKrahn.lean` (`section_6_2_faber_krahn` in `Paper/Lemmas.lean`). Theorem 1.3 and Proposition 6.2 use it.

## Conventions

- The torus has even side $L \ge 4$. The hopping amplitude is 1, $J = 4/U$ and $R = J^{-1/(d+2)}$.
- `torusE d L U h` and `torusF d L U h` are ground energies at $N - h$ electrons, for $h \le N$.
- Dirichlet eigenvalues are defined by the min-max principle over smooth functions with compact support. The first one is a genuine infimum for every nonempty open set, because such a set contains a small ball (`dirichletEig_genuine`).
- The exchange density $a$ is defined as an upper limit along even tori. `section_1_1_exchange_density` proves that the limit exists and is positive.
- A ground state is a positive operator of trace one on Fock space, carried by the sector, with the lowest energy. So mixed states are included.
- A spin state on $\mathbb{Z}^d$ is a consistent family of density matrices on finite windows. Limits are limits of all matrix entries on every window.
- Limits of the form "as $R \to \infty$ with $L/R \to \infty$" are written with thresholds: for every $\varepsilon > 0$ there are $R_0$ and $M_0$ such that the bound holds for all $R \ge R_0$ and $L \ge M_0 R$.

## Reading Theorem 1.1

The constants $c_0(d)$, $c_d$ and $C_d$ depend on the dimension only and are the same for both Hamiltonians. The mixture is an equality of all window matrices. The theorem does not say which domains occur at fixed coupling, and it does not give the volume fraction as a function of $c$.

## Differences between the proofs

The main statements are those of the paper. Some proofs are different; see the last section of [WHAT_TO_READ.md](WHAT_TO_READ.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
