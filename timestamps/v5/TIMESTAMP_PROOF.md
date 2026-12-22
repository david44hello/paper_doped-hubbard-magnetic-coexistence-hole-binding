# Cryptographic Timestamp Proof — paper_doped-hubbard-magnetic-coexistence-hole-binding (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_doped-hubbard-magnetic-coexistence-hole-binding (v5)`
- **Proof Package Generated:** `2026-12-22 21:41:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6ae328ccd06cfee7f884bca1d3ba49cbb6b067f48687247a5171b0a6f3b80022`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 21:41:24 UTC** (signed by DigiCert, serial `0xA3CBD38909EC9DE4E5A158E03A6A375D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 21:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf` | 625,060 | `40dad72dec6274ad3d9ecae7a39a494b7ab19c27a312e18876e78d4d4da3a9b1` |
| `doped_hubbard_magnetic_coexistence_hole_binding_v5.tex` | 137,803 | `9b86d82a1cdf300739be67b4f240d28b930e1920ea2e76dc34311b78f6240941` |
| `source.zip` | 49,837 | `c41bba7d20221d9ef0e276d97077b5dde537b390da2bff5a300e963a2b735491` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6ae328ccd06cfee7f884bca1d3ba49cbb6b067f48687247a5171b0a6f3b80022`) at **`2026-12-22 21:41:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf.tsr` certifies `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf` (SHA-256 `40dad72dec6274ad3d9ecae7a39a494b7ab19c27a312e18876e78d4d4da3a9b1`) at **`2026-12-22 21:41:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6ae328ccd06cfee7f884bca1d3ba49cbb6b067f48687247a5171b0a6f3b80022`) — **Pending Bitcoin confirmation — submitted 2026-12-22 21:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf.ots` certifies `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf` (SHA-256 `40dad72dec6274ad3d9ecae7a39a494b7ab19c27a312e18876e78d4d4da3a9b1`) — **Pending Bitcoin confirmation — submitted 2026-12-22 21:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25544586
- **GitHub:** https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25544586`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_doped-hubbard-magnetic-coexistence-hole-binding`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf` and `doped_hubbard_magnetic_coexistence_hole_binding_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
