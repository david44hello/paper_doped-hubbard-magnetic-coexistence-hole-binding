# Cryptographic Timestamp Proof — paper_doped-hubbard-magnetic-coexistence-hole-binding (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_doped-hubbard-magnetic-coexistence-hole-binding (v1)`
- **Proof Package Generated:** `2026-12-20 07:38:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4f08f4cd861022dc3ff2edb8833878f94f8f5a58a113d326dfdea9421100336f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 07:38:02 UTC** (signed by DigiCert, serial `0xC9CE92ECCA7130DE6C872F01E2C1D3F7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 07:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf` | 499,524 | `89146fb3aeb57b1f83563d2b1056bd88d30975580c7206b36eaca3e62e0d9717` |
| `doped_hubbard_magnetic_coexistence_hole_binding_v1_source.zip` | 33,500 | `49eab2bfa3e32804ce93754177c554ccfb12cec0a1f4d01fece0aa5b0ab845f7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4f08f4cd861022dc3ff2edb8833878f94f8f5a58a113d326dfdea9421100336f`) at **`2026-12-20 07:38:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf.tsr` certifies `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf` (SHA-256 `89146fb3aeb57b1f83563d2b1056bd88d30975580c7206b36eaca3e62e0d9717`) at **`2026-12-20 07:38:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4f08f4cd861022dc3ff2edb8833878f94f8f5a58a113d326dfdea9421100336f`) — **Pending Bitcoin confirmation — submitted 2026-12-20 07:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf.ots` certifies `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf` (SHA-256 `89146fb3aeb57b1f83563d2b1056bd88d30975580c7206b36eaca3e62e0d9717`) — **Pending Bitcoin confirmation — submitted 2026-12-20 07:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25442553
- **GitHub:** https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25442553`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf` and `doped_hubbard_magnetic_coexistence_hole_binding_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
