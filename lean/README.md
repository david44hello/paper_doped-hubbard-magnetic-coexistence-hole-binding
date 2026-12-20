# Lean 4 Formalization: Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding).

This folder formalizes all main results of the paper on the square ($d = 2$) and simple cubic ($d = 3$) lattices at unit hopping ($t = 1$, $J = 4/U$, $R = J^{-1/(d+2)}$): Theorem 1.1 (local ferromagnetic/antiferromagnetic phase coexistence in both the thermodynamic-limit-first iterated regime and the joint limit $L/R \to \infty$, $\delta R^d \to c$, for both the centered repulsive Hubbard and projected $t$–$J$ Hamiltonians), Theorem 1.2 (uniform per-hole comparison $|X_h - Y_h| \le C_d h U^{-2/(d+1)}$ with no system-size restriction, and matching crossover energy bounds through $\max\{R^{-2}, \delta^{2/d}\}$ for $L \ge C'_d R$), and Theorem 1.3 (unpinned one-hole energy asymptotic $R^2 X_1, R^2 Y_1 \to C_1$, unpinned two-hole ground-energy binding bounds in both models, the Hubbard charge gap corollary via particle–hole symmetry, thermodynamic-limit-first energy consequences and finite-$U$ binding, and under a weak pin on the optimal ball $D$, $L^1_{\mathrm{loc}}$ convergence of both rescaled vacancy probability and net deficit to $\phi^2$ together with asymptotically maximal total spin $|D|^{-2}\langle(\sum_{i \in D}\mathbf{S}_i)^2\rangle \to 1/4$).

All 36 mapped declarations use only Lean's three standard kernel axioms (zero custom axioms): 15 declarations prove the paper's main theorems and supporting propositions (`Proposition 3.2`, `Proposition 4.3`, `Proposition 5.1`, and Section 6.3 deductions) from explicit named many-body, functional-analytic, and external hypotheses (`HubbardTheory` and `PaperInputs`, citing Grover `arXiv:2612.19847v1` Eq. (2) for the half-filled charge reference and Eqs. (4)–(7) for defect-curve conventions), while 21 declarations prove concrete finite-dimensional spin-$1/2$, spectral, Bessel, spherical-Bessel, variational, and analytic cores plus consistency of the abstract hypothesis record from Mathlib and Lean's three standard axioms alone.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the complete claim breakdown, explicit assumptions, attribution to prior work, and verification details.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run from the `lean/` directory:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 36 distinct declarations across 36 mapped rows (6 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
