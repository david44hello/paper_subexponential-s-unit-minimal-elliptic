# S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-23)  
**Zenodo DOI (latest version):** [10.5281/zenodo.25148806](https://doi.org/10.5281/zenodo.25148806)  
**Hexagon Math:** [hexagonmath.org/2612.01636](https://hexagonmath.org/2612.01636)  
**Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/main/timestamps)

## Overview

This repository accompanies the standalone preprint:

> **S-Unit Counts Are Subexponential; Minimal Elliptic Integral Points Are Uniformly Bounded**  
> Dave Goel

Assuming the effective truncated Vojta inequality of OpenAI (2026), we introduce a combinatorial contact-compression method resolving two classical counting barriers over varying number fields of bounded degree:

- **Theorem 1.1 (Rank-Free Uniform Bounds for Minimal Elliptic Integral Points):** For every integer `d ≥ 1` and `ε > 0`, the maximal number of good-place `S`-integral points (and hence locally minimal `S`-integral points) on an elliptic curve `E/K` with `[K : ℚ] ≤ d` and `#S = s` is at most `C_eff^ell(d, ε) exp(ε s)`, independent of Mordell–Weil rank, additive bad reduction, and twists. Over `ℚ` with `S = ∅` this answers Buzzard's (2010) unboundedness question in the negative, and with `S = {2, 3}` uniformly bounds integral solutions to Mordell's equation `y² = x³ + k` for nonzero `k` sixth-power-free outside `{2, 3}`.
- **Theorem 1.2 (Subexponential Two-Variable Unit and `S`-Unit Counts):** Breaks the exponential barriers of Evertse (1984) and Beukers–Schlickewei (1996), establishing effective subexponential bounds `C_eff^unit(d, ε) exp(ε r)` and `C_eff^(S-unit)(d, ε) exp(ε s)` over varying fields of degree at most `d`.
- **Theorem 1.3 (Subexponential Thue–Mahler and Thue Counts):** Breaks the exponential barriers of Evertse (1984, 1997) and Bombieri–Schmidt (1987) for fixed form degree `m ≥ 3` with at least three distinct roots over varying bounded-degree number fields.

## Lean 4 Formalization

Lean 4 source: [`lean/`](lean/) (unchanged from [`v2`](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v2/lean); checked with `lake comparator` using `nanoda 0.4.32`). All 28 theorems, propositions, lemmas, and corollaries in the paper have Lean counterparts: 12 lemmas (Lemmas 2.2, 2.4, 2.6, 3.2, 3.3, 4.1–4.5, 5.1, and 6.2, several in the form of their algebraic, lattice, or valuation core) are proved unconditionally; Corollary 5.5 proves its valuation arithmetic unconditionally and deduces its Mordell transfer bounds conditionally from Theorem 1.1's bound passed as a theorem input; and the other 15 statements (including Theorems 1.1–1.3) are proved conditionally from explicit hypotheses — Premise `(V_A)` from `[OAI26, Theorem A]`, the Mahler-measure bounds of `[BG06]`, the one-dimensional cubic Bézout bound, the Dirichlet `S`-unit rank, and classical arithmetic-geometry inputs — passed as theorem inputs rather than proved in Lean (no custom Lean axioms are declared). Building these hypotheses from given curves, twists, and forms over varying number fields, the effectivity and computability claims, and geometric strong log resolution remain outside the formalization. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).

## Contents

- `paper/s_unit_subexponential_minimal_elliptic_v4.pdf` — Standalone preprint, version `v4` (28 pages; MD5 `e146e276abf5bcec0aa2238a996327bc`).
- `paper/s_unit_subexponential_minimal_elliptic_v4.tex` — Single-source public LaTeX file compiling identically to the PDF above (MD5 `0e8eb01d56f3051b339f2d497a104372`).
- `lean/` — Lean 4 formalization companion and comparator suite (Apache License, Version 2.0; unchanged from `v2`).
- `SHA256SUMS` — SHA-256 checksums for tracked repository files.
- Earlier versions: tag [`v3`](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v3), tag [`v2`](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v2), and tag [`v1.04`](https://github.com/david44hello/paper_subexponential-s-unit-minimal-elliptic/tree/v1.04).

## License

- Manuscript (`paper/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 09:32:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980909** (`2026-12-20 10:14:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:34:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
