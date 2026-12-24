<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-22-000105](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000105&version=2).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_doped-hubbard-magnetic-coexistence-hole-binding/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model

This folder proves the three main theorems of the paper on the square and the simple cubic lattice ($d = 2, 3$). The statements are about the actual Hubbard and projected t-J Hamiltonians on the fermionic Fock space of the torus.

- **Theorem 1.1** (local coexistence of a saturated and an antiferromagnetic phase): proved.
- **Theorem 1.2** (uniform comparison of doping energies, and the crossover bounds): proved.
- **Theorem 1.3** (one-hole asymptotics, two-hole binding, charge gap, pinned droplet): proved. The classical Faber–Krahn inequality, which Mathlib does not contain, is proved here too.

No outside result is assumed, and all proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the fifteen compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
