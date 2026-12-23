# Cryptographic Timestamp Proof — paper_strong-tate-joint-sato-tate-hyperkahler (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-tate-joint-sato-tate-hyperkahler (v2)`
- **Proof Package Generated:** `2026-12-23 13:50:59 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d2b5b6acba06f44aa41424ce09b1fe4c7a15c14c067cba855e6298e00cf3574e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:50:58 UTC** (signed by DigiCert, serial `0x287394A0D9EFC12A82FC780E0B57C726`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981317 at 2026-12-23 15:06:02 UTC** (block hash `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf` | 671,754 | `a5e241a4ad722b9657abbc36978cbf443ac0cafa3211d05fecb9238baf0f70df` |
| `strong_tate_joint_sato_tate_hyperkahler_v2_source.zip` | 44,196 | `6044ca31df9edc3205850c1dcec7619877171e60cf2fa4efb67a2504575c20af` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d2b5b6acba06f44aa41424ce09b1fe4c7a15c14c067cba855e6298e00cf3574e`) at **`2026-12-23 13:50:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf.tsr` certifies `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf` (SHA-256 `a5e241a4ad722b9657abbc36978cbf443ac0cafa3211d05fecb9238baf0f70df`) at **`2026-12-23 13:50:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d2b5b6acba06f44aa41424ce09b1fe4c7a15c14c067cba855e6298e00cf3574e`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).
- **OpenTimestamps (`.ots`):** `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf.ots` certifies `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf` (SHA-256 `a5e241a4ad722b9657abbc36978cbf443ac0cafa3211d05fecb9238baf0f70df`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25567662
- **GitHub:** https://github.com/david44hello/paper_strong-tate-joint-sato-tate-hyperkahler/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25567662`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-tate-joint-sato-tate-hyperkahler/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-tate-joint-sato-tate-hyperkahler`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-tate-joint-sato-tate-hyperkahler (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf` and `strong_tate_joint_sato_tate_hyperkahler_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
