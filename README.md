# Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record & proofs (MathPreprints):** https://mathpreprints.org/RHELZ.ZPOBT
- **Current public version:** v4 (December 22, 2026; original v1: December 20, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25442552
- **Zenodo v4 DOI:** https://doi.org/10.5281/zenodo.25518167
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps

[Read the `v4` paper](paper/doped_hubbard_magnetic_coexistence_hole_binding_v4.pdf) · [`v4` LaTeX source](paper/doped_hubbard_magnetic_coexistence_hole_binding_v4.tex)

## Abstract

We prove local phase coexistence in ground states of the repulsive Hubbard model on the square and simple cubic lattices. In hopping units, take the thermodynamic limit and then let the repulsion U tend to infinity with the hole density times (U/4)^(d/(d+2)) tending to a small positive number c. Every translation-averaged local spin limit is a mixture of a saturated ferromagnet and a state minimizing the undoped Heisenberg antiferromagnet's energy density, with the ferromagnetic fraction bounded above and below by positive constants times c. We compare the doping energy with that of the projected t-J model at J = 4/U, with error O(U^(-2/(d+1))) per hole uniformly in volume and hole number after subtracting the atomic cost, and obtain matching bounds up to constants through the crossover in density. At one hole we determine the exact leading correction to the charge gap by a continuum ball variational principle; a weak pin on the optimal ball yields the first Dirichlet vacancy profile and asymptotically maximal total spin there. Without a pin, two holes bind in ground energy at all sufficiently large finite repulsions on sufficiently large even tori. The magnetic, droplet, and binding results also hold in the projected t-J model.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v4/lean (checked with `lake comparator` using `nanoda 0.4.32`). All 15 checked statements (both limit orders of Theorem 1.1, both parts of Theorem 1.2, the one-hole asymptotics, two-hole binding, charge gap, and pinned droplet of Theorem 1.3, its two remarks on the thermodynamic limit taken first and on binding at fixed coupling, the existence and uniqueness of the optimal radius, the existence of the exchange density a, the existence of the joint and iterated limits in Theorem 1.1, and the existence of the pinned ground states) are proved unconditionally using only Lean's three standard axioms. The Lean proofs of Theorem 1.1, the Faber–Krahn inequality, and some steps in Sections 5–7 differ from the printed ones, and Lemma 6.1 (width <= 1 and constant C(d) in (6.2); on the torus, mean absolute reading error; in the open cube, one vacancy, mean reading only, no local spin-matrix statement) and the stability part of Proposition 6.2 (cubes centered on the ball) are formalized in restricted forms.

## Contents

- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v4.pdf` — Preprint PDF (`v4`, 22 pages; MD5 `94b397053261108267acb37175b4994c`)
- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v4.tex` — Standalone LaTeX source (`v4`; MD5 `a1eee8a37de90f0b1aac626969f14fc8`)
- `lean/` — Lean 4 formalization (`15` compared statements, all `15` proved unconditionally using only Lean's three standard axioms; includes `RegistryChallenge.lean`, `comparator.json`, and verification guide)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v4` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 07:38:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980901** (`2026-12-20 07:58:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:46:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980921** (`2026-12-20 11:52:20 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:08:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps/v4/SHA256SUMS.txt) (250 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 08:50:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981150** (`2026-12-22 09:09:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
