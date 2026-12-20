# Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean scope wording clarified)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25452179](https://doi.org/10.5281/zenodo.25452179) · [Zenodo (`v2`): 10.5281/zenodo.25448738](https://doi.org/10.5281/zenodo.25448738) · [Zenodo (`v1`): 10.5281/zenodo.25442553](https://doi.org/10.5281/zenodo.25442553) · [Latest version (Zenodo): 10.5281/zenodo.25442552](https://doi.org/10.5281/zenodo.25442552)  
**GitHub release tags:** [`v3`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v3) · [`v2`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v2) · [`v1`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([verification README](lean/README.md), [claim map](lean/CLAIM_MAP.tsv)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps)

[Read the v3 paper](paper/doped_hubbard_magnetic_coexistence_hole_binding_v3.pdf) · [v3 LaTeX source](paper/doped_hubbard_magnetic_coexistence_hole_binding_v3.tex)

## Summary

We prove local phase coexistence in ground states of the repulsive Hubbard model on the square and simple cubic lattices. In hopping units, take the thermodynamic limit and then let the repulsion $`U`$ tend to infinity with the hole density times $`(U/4)^{d/(d+2)}`$ tending to a small positive number $`c`$. Every translation-averaged local spin limit is a mixture of a saturated ferromagnet and a state minimizing the undoped Heisenberg antiferromagnet's energy density, with the ferromagnetic fraction bounded above and below by positive constants times $`c`$. We compare the doping energy with that of the projected $`t`$–$`J`$ model at $`J = 4/U`$, with error $`O(U^{-2/(d+1)})`$ per hole uniformly in volume and hole number after subtracting the atomic cost, and obtain matching bounds up to constants through the crossover in density. At one hole we determine the exact leading correction to the charge gap by a continuum ball variational principle; a weak pin on the optimal ball yields the first Dirichlet vacancy profile and asymptotically maximal total spin there. Without a pin, two holes bind in ground energy at all sufficiently large finite repulsions on sufficiently large even tori. The magnetic, droplet, and binding results also hold in the projected $`t`$–$`J`$ model. Key deductions and supporting results are verified in Lean.

## Contents

- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v3.pdf` — Version v3 preprint (22 pages, US Letter)
- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v3.tex` — Standalone LaTeX source for version v3
- `lean/` — Lean 4.35.0 formalization of selected finite-dimensional spin, Bessel, and scaling lemmas and conditional deductions from explicit many-body and continuum hypotheses, claim map, audit scripts, and [verification README](lean/README.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v3.pdf` and `paper/doped_hubbard_magnetic_coexistence_hole_binding_v3.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 07:38:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980901** (`2026-12-20 07:58:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:46:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980921** (`2026-12-20 11:52:20 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:08:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
