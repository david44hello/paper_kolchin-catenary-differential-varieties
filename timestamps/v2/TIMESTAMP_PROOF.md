# Cryptographic Timestamp Proof — paper_kolchin-catenary-differential-varieties (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kolchin-catenary-differential-varieties (v2)`
- **Proof Package Generated:** `2026-12-23 12:40:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5af87ae441dac0bf84b4db222c7e49156b5db7910592d1d23f7fa427ad93e88c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:40:15 UTC** (signed by DigiCert, serial `0xA25D3D462A2027D147EC74C3436CE3FD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kolchin_catenary_differential_varieties_v2_frozen.pdf` | 569,483 | `1cbae712bebdae8047f3e8141ed9b2d87b9ac6a415411815de72bf0a7484a43a` |
| `kolchin_catenary_differential_varieties_v2.tex` | 70,618 | `80447760bffa28542e8667d21de9dd5f83d485d0d0b2297f6296192bba69b32d` |
| `kolchin_catenary_differential_varieties_v2_source.zip` | 24,025 | `b7e1f4a1ec0a095f87a74fc9675c8a6ca429bf067fe59e47cd955beb0f6a7135` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5af87ae441dac0bf84b4db222c7e49156b5db7910592d1d23f7fa427ad93e88c`) at **`2026-12-23 12:40:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kolchin_catenary_differential_varieties_v2_frozen.pdf.tsr` certifies `kolchin_catenary_differential_varieties_v2_frozen.pdf` (SHA-256 `1cbae712bebdae8047f3e8141ed9b2d87b9ac6a415411815de72bf0a7484a43a`) at **`2026-12-23 12:40:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5af87ae441dac0bf84b4db222c7e49156b5db7910592d1d23f7fa427ad93e88c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kolchin_catenary_differential_varieties_v2_frozen.pdf.ots` certifies `kolchin_catenary_differential_varieties_v2_frozen.pdf` (SHA-256 `1cbae712bebdae8047f3e8141ed9b2d87b9ac6a415411815de72bf0a7484a43a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25566185
- **GitHub:** https://github.com/david44hello/paper_kolchin-catenary-differential-varieties/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25566185`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kolchin-catenary-differential-varieties/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kolchin-catenary-differential-varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_kolchin-catenary-differential-varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kolchin_catenary_differential_varieties_v2_frozen.pdf` and `kolchin_catenary_differential_varieties_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
