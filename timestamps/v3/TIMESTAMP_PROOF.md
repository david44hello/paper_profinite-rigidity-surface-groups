# Cryptographic Timestamp Proof — paper_profinite-rigidity-surface-groups (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_profinite-rigidity-surface-groups (v3)`
- **Proof Package Generated:** `2026-12-23 15:30:55 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5adc270a6dc2d99601de092a63ebd14317b7ab9870c2a0f761ebca9996122b0a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:30:54 UTC** (signed by DigiCert, serial `0xBF9060112B405A0539685CE05B998C4B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `profinite_rigidity_surface_groups_v3_frozen.pdf` | 493,049 | `9fce492bf0c827a803120a41d2c4b65e673084bd2e34ddf77fc90edfafac7079` |
| `profinite_rigidity_surface_groups_v3_source.zip` | 15,217 | `d0ba006f1854934a2a4ff74ef7bcc50f188396cfcb3bf6e6a69ac60fec4a2907` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5adc270a6dc2d99601de092a63ebd14317b7ab9870c2a0f761ebca9996122b0a`) at **`2026-12-23 15:30:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `profinite_rigidity_surface_groups_v3_frozen.pdf.tsr` certifies `profinite_rigidity_surface_groups_v3_frozen.pdf` (SHA-256 `9fce492bf0c827a803120a41d2c4b65e673084bd2e34ddf77fc90edfafac7079`) at **`2026-12-23 15:30:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5adc270a6dc2d99601de092a63ebd14317b7ab9870c2a0f761ebca9996122b0a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `profinite_rigidity_surface_groups_v3_frozen.pdf.ots` certifies `profinite_rigidity_surface_groups_v3_frozen.pdf` (SHA-256 `9fce492bf0c827a803120a41d2c4b65e673084bd2e34ddf77fc90edfafac7079`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25453246
- **GitHub:** https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25453246`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_profinite-rigidity-surface-groups/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_profinite-rigidity-surface-groups`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `profinite_rigidity_surface_groups_v3_frozen.pdf` and `profinite_rigidity_surface_groups_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
