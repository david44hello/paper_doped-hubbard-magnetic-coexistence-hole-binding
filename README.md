# Two Holes Bind and Magnetic Phases Coexist in the Repulsive Hubbard Model

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record & proofs (MathPreprints):** https://mathpreprints.org/RHELZ.ZPOBT
- **Current public version:** v5 (December 22, 2026; original v1: December 20, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25442552
- **Zenodo v5 DOI:** https://doi.org/10.5281/zenodo.25544586
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/main/timestamps

[Read the `v5` paper](paper/doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf) · [`v5` LaTeX source](paper/doped_hubbard_magnetic_coexistence_hole_binding_v5.tex)

## Abstract

By Nagaoka's theorem, one hole at infinite repulsion turns the Hubbard model into a ferromagnet. We study finite repulsion and more holes, on the square and simple cubic lattices. We prove that two holes bind at every sufficiently large repulsion, on sufficiently large even tori. In the limit of strong repulsion and low, suitably scaled hole density, every translation-averaged local spin limit of ground states is a mixture of two phases with positive weights: a saturated ferromagnet and a state of minimal antiferromagnetic energy. For one hole we find the exact leading correction to the charge gap, given by a variational problem on balls. If a weak potential pins the hole, the total spin in the optimal ball is asymptotically maximal. We also compare the energies with those of the projected t-J model, uniformly in the volume and the number of holes, and the magnetic, droplet and binding results hold in that model too.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v5/lean (checked with `lake comparator` using `nanoda 0.4.32`; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000105&version=1 ). All 15 checked statements (both limit orders of Theorem 1.1, both parts of Theorem 1.2, the one-hole asymptotics, two-hole binding, charge gap, and pinned droplet of Theorem 1.3, its two remarks on the thermodynamic limit taken first and on binding at fixed coupling, the existence and uniqueness of the optimal radius, the existence of the exchange density a, the existence, for every c > 0, of ground states with joint and with iterated limits as in Theorem 1.1, and the existence of the pinned ground states) are proved unconditionally using only Lean's three standard axioms. Corollary 5.2, the explicit lower bound (1.1) and Lemmas 7.1, 7.2 and 8.1–8.3 are not formalized in Lean as stated. The Lean proofs of Theorem 1.1, of Proposition 5.1, of half filling (for large U), of the Faber–Krahn inequality (cited in the paper), and of some steps in the proofs for Sections 4–7 differ from the printed ones. Lemma 6.1 (finitely many outcomes, pure states, real in the open cube; width <= 1 and constant C(d) in (6.2) and in the reading error; on the torus, mean absolute reading error; in the open cube, one vacancy, mean reading only, no bound on E⟨K⟩_s in (6.1), no local spin-matrix statement) and the stability part of Proposition 6.2 (cubes centered on the ball) are formalized in restricted forms.

## Contents

- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf` — Preprint PDF (`v5`, 36 pages; MD5 `08dc09663ad73fbe82f883048068822c`)
- `paper/doped_hubbard_magnetic_coexistence_hole_binding_v5.tex` — Standalone LaTeX source (`v5`; MD5 `346e5aa8f2e62e4f94d84e964d8087c4`)
- `lean/` — Lean 4 formalization (`15` compared statements, all `15` proved unconditionally using only Lean's three standard axioms; includes `RegistryChallenge.lean`, `comparator.json`, and verification guide)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v5` release files (excluding `timestamps/`)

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
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 21:41:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981232** (`2026-12-22 21:54:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
