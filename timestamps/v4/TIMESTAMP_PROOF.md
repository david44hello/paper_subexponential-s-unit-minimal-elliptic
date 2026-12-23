# Cryptographic Timestamp Proof — paper_subexponential-s-unit-minimal-elliptic (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_subexponential-s-unit-minimal-elliptic (v4)`
- **Proof Package Generated:** `2026-12-23 01:34:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `16be51f83b5cd7ae9768a94b73e224bef74ff1b289b180325eebe1e2ba343bba`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:34:40 UTC** (signed by DigiCert, serial `0x53BDBB8A41E17F62145DDFE9E833BFFB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981260 at 2026-12-23 02:16:05 UTC** (block hash `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `s_unit_subexponential_minimal_elliptic_v4.pdf` | 933,169 | `1ef035b1c48bf5d17907052cd02b3e16c098f50d4b1b7ef11443c68228d7a4be` |
| `s_unit_subexponential_minimal_elliptic_v4.tex` | 170,345 | `bc5f55218d4bbdcaaec72704a6ee54f1f3e445265b6374c25d849fc3022e0ca0` |
| `s_unit_subexponential_minimal_elliptic_v4_source.zip` | 48,987 | `a8f509fff6805b93ed26657f3324a21df41c2a8ebd486a4713825306e5247ecf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `16be51f83b5cd7ae9768a94b73e224bef74ff1b289b180325eebe1e2ba343bba`) at **`2026-12-23 01:34:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `s_unit_subexponential_minimal_elliptic_v4.pdf.tsr` certifies `s_unit_subexponential_minimal_elliptic_v4.pdf` (SHA-256 `1ef035b1c48bf5d17907052cd02b3e16c098f50d4b1b7ef11443c68228d7a4be`) at **`2026-12-23 01:34:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `16be51f83b5cd7ae9768a94b73e224bef74ff1b289b180325eebe1e2ba343bba`) — **Confirmed in Bitcoin block #981260 at `2026-12-23 02:16:05 UTC`** (block `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`).
- **OpenTimestamps (`.ots`):** `s_unit_subexponential_minimal_elliptic_v4.pdf.ots` certifies `s_unit_subexponential_minimal_elliptic_v4.pdf` (SHA-256 `1ef035b1c48bf5d17907052cd02b3e16c098f50d4b1b7ef11443c68228d7a4be`) — **Confirmed in Bitcoin block #981260 at `2026-12-23 02:16:05 UTC`** (block `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548484
- **GitHub:** https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548484`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_subexponential-s-unit-minimal-elliptic (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `s_unit_subexponential_minimal_elliptic_v4.pdf` and `s_unit_subexponential_minimal_elliptic_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
